import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveScheduledCellStart

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped ENNReal
noncomputable section

structure ScheduleParameters (b α σ c : ℝ) (A S : ℕ) : Prop where
  base : 24 ≤ b
  diophantine : 0 < σ
  scale : 0 < c
  scale_le : c ≤ 1/8
  horizon : 65536 ≤ A
  exponent : 4*S ≤ A
  growth : (A:ℝ) ≤ b^S
  return_bound : 33/σ ≤ b
  geometry_bound : 4608/(c*(initialVelocityMargin/2)) ≤ b
  padding_bound : 2+1024/(initialVelocityMargin/2) ≤ b
  velocity_bound : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2
  frequency : (α:UnitAddCircle)∈BaseDiophantine.good σ

structure ScheduledInterval (b α : ℝ) (hb : 0 < b) (c : ℝ) (A M L j : ℕ) where
  left : ℝ
  right : ℝ
  radius : c*(b⁻¹)^(2*squareHorizon A j) ≤ (right-left)/4
  state : ScheduledMovingCell b α hb c A M L j (3+j) (Ioo left right)

def ScheduledInterval.carrier {b α : ℝ} {hb : 0 < b} {c : ℝ} {A M L j : ℕ}
    (I : ScheduledInterval b α hb c A M L j) : Set ℝ := Ioo I.left I.right

structure ScheduledSubdivision {b α : ℝ} {hb : 0 < b} {c : ℝ} {A M L j : ℕ}
    (I : ScheduledInterval b α hb c A M L j) where
  count : ℕ
  keep : Fin count→Bool
  left : Fin count→ℝ
  right : Fin count→ℝ
  subset : ∀ k, Ioo (left k) (right k)⊆I.carrier
  disjoint : Pairwise (fun i k => Disjoint (Ioo (left i) (right i)) (Ioo (left k) (right k)))
  loss : volume (I.carrier \ ⋃ k, if keep k then Ioo (left k) (right k) else ∅) ≤
    dyadicStageLoss j*volume I.carrier
  radius : ∀ k, c*(b⁻¹)^(2*squareHorizon A (j+1)) ≤ (right k-left k)/4
  state : ∀ k, keep k=true →
    ScheduledMovingCell b α hb c A M L (j+1) (3+(j+1)) (Ioo (left k) (right k))
  child : ∀ k h, I.state.IsChild (state k h)

def ScheduledInterval.subdivision {b α σ : ℝ} {hb : 0 < b} {c : ℝ} {A S M L j : ℕ}
    (param : ScheduleParameters b α σ c A S) (I : ScheduledInterval b α hb c A M L j) :
    ScheduledSubdivision I := by
  classical
  let h := ScheduledMovingCell.refine b α σ c param.base hb param.diophantine param.scale param.scale_le
    param.horizon param.exponent param.growth param.return_bound param.geometry_bound param.padding_bound
    param.velocity_bound param.frequency I.radius I.state
  let N := h.choose
  let keep := h.choose_spec.choose
  let l := h.choose_spec.choose_spec.choose
  let r := h.choose_spec.choose_spec.choose_spec.choose
  have hRows := h.choose_spec.choose_spec.choose_spec.choose_spec
  let hStates := hRows.2.2.2.2
  exact ⟨N,keep,l,r,fun k => (hRows.2.1 k).1,hRows.2.2.1,hRows.2.2.2.1,
    fun k => (hRows.2.1 k).2,fun k hk => (hStates k hk).choose,
      fun k hk => (hStates k hk).choose_spec⟩

structure ScheduledLayer (b α : ℝ) (hb : 0 < b) (c : ℝ) (A M L j : ℕ) where
  count : ℕ
  interval : Fin count→ScheduledInterval b α hb c A M L j
  disjoint : Pairwise (fun i k => Disjoint (interval i).carrier (interval k).carrier)

def ScheduledLayer.carrier {b α : ℝ} {hb : 0 < b} {c : ℝ} {A M L j : ℕ}
    (X : ScheduledLayer b α hb c A M L j) : Set ℝ := ⋃ i,(X.interval i).carrier

structure ScheduledLayerRefinement {b α : ℝ} {hb : 0 < b} {c : ℝ} {A M L j : ℕ}
    (X : ScheduledLayer b α hb c A M L j) where
  layer : ScheduledLayer b α hb c A M L (j+1)
  predecessor : Fin layer.count→Fin X.count
  subset : ∀ k, (layer.interval k).carrier⊆(X.interval (predecessor k)).carrier
  child : ∀ k, (X.interval (predecessor k)).state.IsChild (layer.interval k).state
  loss : ∀ i, volume ((X.interval i).carrier \ layer.carrier) ≤
    dyadicStageLoss j*volume (X.interval i).carrier

set_option maxHeartbeats 450000 in
/-- Combine the retained children of all old cells. The predecessor
is retained and loss is charged to each parent individually. -/
def ScheduledLayer.refine {b α σ : ℝ} {hb : 0 < b} {c : ℝ} {A S M L j : ℕ}
    (param : ScheduleParameters b α σ c A S) (X : ScheduledLayer b α hb c A M L j) :
    ScheduledLayerRefinement X := by
  classical
  let Q (i : Fin X.count) := (X.interval i).subdivision param
  let Child := Σ i : Fin X.count, {k : Fin (Q i).count // (Q i).keep k=true}
  let e : Fin (Fintype.card Child)≃Child := (Fintype.equivFin Child).symm
  let Y (a : Child) : ScheduledInterval b α hb c A M L (j+1) :=
    ⟨(Q a.1).left a.2.val,(Q a.1).right a.2.val,(Q a.1).radius a.2.val,(Q a.1).state a.2.val a.2.property⟩
  have sub (a : Child) : (Y a).carrier⊆(X.interval a.1).carrier := (Q a.1).subset a.2.val
  have pair : Pairwise (fun a k : Child => Disjoint (Y a).carrier (Y k).carrier) := by
    rintro ⟨i,a⟩ ⟨k,z⟩ hne
    by_cases hik : i=k
    · subst k
      exact (Q i).disjoint (fun h => hne (congrArg (Sigma.mk i) (Subtype.ext h)))
    · exact (X.disjoint hik).mono (sub ⟨i,a⟩) (sub ⟨k,z⟩)
  let new : ScheduledLayer b α hb c A M L (j+1) :=
    ⟨Fintype.card Child,fun k => Y (e k),fun _ _ hne => pair (e.injective.ne hne)⟩
  refine ⟨new,fun k => (e k).1,fun k => sub (e k),fun k => (Q (e k).1).child (e k).2.val (e k).2.property,?_⟩
  intro i
  have hIncl : (⋃ k, if (Q i).keep k then Ioo ((Q i).left k) ((Q i).right k) else ∅)⊆new.carrier := by
    intro τ hτ
    obtain ⟨k,hk⟩ := mem_iUnion.mp hτ
    by_cases hKeep : (Q i).keep k=true
    · refine mem_iUnion.mpr ⟨e.symm ⟨i,k,hKeep⟩,?_⟩
      change τ∈(Y (e (e.symm ⟨i,k,hKeep⟩))).carrier
      rw [e.apply_symm_apply]
      simpa only [hKeep,if_true] using hk
    · rw [if_neg hKeep] at hk
      exact hk.elim
  have hDiff : (X.interval i).carrier \ new.carrier ⊆
      (X.interval i).carrier \ (⋃ k, if (Q i).keep k then Ioo ((Q i).left k) ((Q i).right k) else ∅) :=
    fun _ h => ⟨h.1,fun hmem => h.2 (hIncl hmem)⟩
  exact (measure_mono hDiff).trans (Q i).loss

def ScheduledLayer.single {b α : ℝ} {hb : 0 < b} {c : ℝ} {A M L j : ℕ}
    (I : ScheduledInterval b α hb c A M L j) : ScheduledLayer b α hb c A M L j :=
  ⟨1,fun _ => I,fun i k hne => (hne (Subsingleton.elim i k)).elim⟩

theorem ScheduledLayer.single_carrier {b α : ℝ} {hb : 0 < b} {c : ℝ} {A M L j : ℕ}
    (I : ScheduledInterval b α hb c A M L j) : (ScheduledLayer.single I).carrier=I.carrier := by
  ext τ
  exact ⟨fun h => (mem_iUnion.mp h).choose_spec,fun h => mem_iUnion.mpr ⟨(0:Fin 1),h⟩⟩

def ScheduledLayer.run {b α σ : ℝ} {hb : 0 < b} {c : ℝ} {A S M L : ℕ}
    (param : ScheduleParameters b α σ c A S) (X : ScheduledLayer b α hb c A M L 0) :
    (j : ℕ)→ScheduledLayer b α hb c A M L j
  | 0 => X
  | j+1 => ((ScheduledLayer.run param X j).refine param).layer

def ScheduledLayer.runStep {b α σ : ℝ} {hb : 0 < b} {c : ℝ} {A S M L : ℕ}
    (param : ScheduleParameters b α σ c A S) (X : ScheduledLayer b α hb c A M L 0) (j : ℕ) :
    ScheduledLayerRefinement (X.run param j) := (X.run param j).refine param

/-- The whole parameter intersection survives with positive measure. -/
theorem ScheduledLayer.retained_pos {b α σ : ℝ} {hb : 0 < b} {c : ℝ} {A S M L : ℕ}
    (param : ScheduleParameters b α σ c A S) (X : ScheduledLayer b α hb c A M L 0)
    (hpos : volume X.carrier≠0) (hfin : volume X.carrier≠∞) :
    0 < volume (⋂ j,(X.run param j).carrier) := by
  apply retained_parameter_branch_pos_of_dyadic_losses volume (fun j => (X.run param j).count)
    (fun j k => ((X.run param j).interval k).carrier)
  · intro j k
    exact measurableSet_Ioo
  · intro j
    exact (X.run param j).disjoint
  · intro j τ hτ
    obtain ⟨k,hk⟩ := mem_iUnion.mp hτ
    exact mem_iUnion.mpr ⟨(X.runStep param j).predecessor k,(X.runStep param j).subset k hk⟩
  · exact hpos
  · exact hfin
  · intro j
    exact (X.runStep param j).loss

/-- At a parameter in the retained intersection, disjoint cells
give one compatible history, rather than unrelated finite stages. -/
theorem ScheduledLayer.retained_path {b α σ : ℝ} {hb : 0 < b} {c : ℝ} {A S M L : ℕ}
    (param : ScheduleParameters b α σ c A S) (X : ScheduledLayer b α hb c A M L 0)
    {τ : ℝ} (hτ : τ∈⋂ j,(X.run param j).carrier) :
    ∃ pick : (j : ℕ)→Fin (X.run param j).count,
      (∀ j, τ∈((X.run param j).interval (pick j)).carrier) ∧
      (∀ j, (X.runStep param j).predecessor (pick (j+1))=pick j) := by
  let ex (j : ℕ) := mem_iUnion.mp (mem_iInter.mp hτ j)
  let pick (j : ℕ) : Fin (X.run param j).count := (ex j).choose
  have hp (j : ℕ) : τ∈((X.run param j).interval (pick j)).carrier := (ex j).choose_spec
  refine ⟨pick,hp,fun j => ?_⟩
  by_contra hne
  exact (Set.disjoint_left.mp ((X.run param j).disjoint hne)) ((X.runStep param j).subset _ (hp (j+1))) (hp j)

#print axioms ScheduledLayer.refine
#print axioms ScheduledLayer.retained_pos
#print axioms ScheduledLayer.retained_path

end
end AutonomousStrange.BaseProjective
