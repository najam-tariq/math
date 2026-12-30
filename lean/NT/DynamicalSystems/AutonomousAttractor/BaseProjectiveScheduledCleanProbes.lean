import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveCriticalLowerWidth

namespace AutonomousStrange.BaseProjective

open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section

/-- An open interval in a single fundamental domain keeps its
real length when projected to the circle. -/
theorem volume_projected_Ioo (a l r : ℝ) (h : Ioo l r⊆Ioc a (a+1)) :
    volume (((↑) : ℝ→UnitAddCircle) '' Ioo l r)=ENNReal.ofReal (r-l) := by
  let q : ℝ→UnitAddCircle := (↑)
  have hg : IsOpen (q '' Ioo l r) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have he : q ⁻¹' (q '' Ioo l r) ∩ Ioc a (a+1)=Ioo l r := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,hyx⟩,hx⟩
      have heq := congrArg (AddCircle.equivIoc (1:ℝ) a) hyx
      rw [AddCircle.equivIoc_coe_eq (h hy),AddCircle.equivIoc_coe_eq hx] at heq
      have heq' : y=x := congrArg Subtype.val heq
      rwa [←heq']
    · intro hx
      exact ⟨⟨x,hx,rfl⟩,h hx⟩
  change volume (q '' Ioo l r)=_
  rw [AddCircle.add_projection_respects_measure (T := (1:ℝ)) a hg.measurableSet]
  change volume (q ⁻¹' (q '' Ioo l r) ∩ Ioc a (a+1))=_
  rw [he,Real.volume_Ioo]

theorem MovingCriticalData.fundamental_open_lift {b α : ℝ} {hb : 0 < b} {U : Set ℝ}
    {region : ℝ→Set UnitAddCircle} {m : ℕ} {W : ℝ}
    (D : MovingCriticalData b α hb U region m W) {τ : ℝ} (hτ : τ∈U) (i : InitialArcLabel) :
    Ioo (D.arcs.left i τ) (D.arcs.right i τ)⊆Ioc (-1/4:ℝ) ((-1/4:ℝ)+1) := by
  have hL := (D.arcs.endpoints τ hτ i).1
  have hcl := closure_minimal (D.fundamental_lift τ hτ i) isClosed_Icc
  rw [closure_Ioo hL.ne] at hcl
  have hl := (hcl (left_mem_Icc.mpr hL.le)).1
  have hr := (hcl (right_mem_Icc.mpr hL.le)).2
  intro x hx
  exact ⟨hl.trans_lt hx.1,by linarith only [hx.2,hr]⟩

/-- The closed mark and its literal open region differ only by
the finitely many endpoint images. -/
theorem MovingArcs.closure_region_ae_eq {U : Set ℝ} {W η speed : ℝ}
    (D : MovingArcs U W η speed) {τ : ℝ} (hτ : τ∈U) :
    closure (D.region τ) =ᵐ[(volume : Measure UnitAddCircle)] D.region τ := by
  let q : ℝ→UnitAddCircle := (↑)
  let l (i : InitialArcLabel) := D.left i τ
  let r (i : InitialArcLabel) := D.right i τ
  let E (i : InitialArcLabel) : Set UnitAddCircle := {q (l i),q (r i)}
  have hCover : D.region τ=⋃ i,q '' Ioo (l i) (r i) := by
    unfold MovingArcs.region
    congr 1
    funext i
    exact (D.endpoints τ hτ i).2
  have hC : closure (D.region τ)⊆⋃ i,q '' Icc (l i) (r i) := by
    apply closure_minimal _ (isClosed_iUnion_of_finite fun i =>
      (isCompact_Icc.image (AddCircle.continuous_mk' (1:ℝ))).isClosed)
    rw [hCover]
    exact iUnion_mono fun i => image_mono Ioo_subset_Icc_self
  have hE : closure (D.region τ) \ D.region τ⊆⋃ i,E i := by
    intro x hx
    obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp (hC hx.1)
    refine mem_iUnion.mpr ⟨i,?_⟩
    by_cases hli : u=l i
    · simp [E,hli]
    by_cases hri : u=r i
    · simp [E,hri]
    exfalso
    apply hx.2
    rw [hCover]
    exact mem_iUnion.mpr ⟨i,u,⟨lt_of_le_of_ne hu.1 (Ne.symm hli),lt_of_le_of_ne hu.2 hri⟩,rfl⟩
  have hNull : volume (⋃ i,E i)=0 := by
    apply measure_iUnion_null_iff.2
    intro i
    have hZero (x : UnitAddCircle) : volume ({x}:Set UnitAddCircle)=0 := by
      rw [←Metric.closedBall_zero,AddCircle.volume_closedBall]
      norm_num
    have he : E i=({q (l i)}:Set UnitAddCircle)∪{q (r i)} := by ext x; simp [E,or_comm]
    rw [he]
    exact nonpos_iff_eq_zero.mp (by
      simpa only [hZero,add_zero] using measure_union_le (μ := (volume : Measure UnitAddCircle))
        ({q (l i)}:Set UnitAddCircle) {q (r i)})
  refine ae_eq_set.mpr ⟨measure_mono_null hE hNull,?_⟩
  exact measure_mono_null (t := ∅) (fun _ h => (h.2 (subset_closure h.1)).elim) measure_empty

theorem MovingCriticalData.closure_ae_eq {b α : ℝ} {hb : 0 < b} {U : Set ℝ}
    {region : ℝ→Set UnitAddCircle} {m : ℕ} {W : ℝ}
    (D : MovingCriticalData b α hb U region m W) {τ : ℝ} (hτ : τ∈U) :
    closure (region τ) =ᵐ[(volume : Measure UnitAddCircle)] region τ := by
  rw [←D.region_eq τ hτ]
  exact D.arcs.closure_region_ae_eq hτ

def criticalProbeLength (b : ℝ) (n : ℕ) : ℝ :=
  criticalBaseLowerWidth b n*((b⁻¹)^4)^n/4

theorem criticalProbeLength_pos (b : ℝ) (hb : 1<b) (n : ℕ) :
    0<criticalProbeLength b n := by
  have hb₀ : 0<b := by linarith
  have he := expandingHalfWidth_pos b hb
  unfold criticalProbeLength criticalBaseLowerWidth
  positivity

theorem criticalProbeLength_le_quarter (b : ℝ) (hb : 1<b) (n : ℕ) :
    criticalProbeLength b n ≤ criticalBaseLowerWidth b n/4 := by
  have hb₀ : 0<b := by linarith
  have he := expandingHalfWidth_pos b hb
  have h₀ : 0 ≤ criticalBaseLowerWidth b n := by unfold criticalBaseLowerWidth; positivity
  have hq : 0 ≤ (b⁻¹)^4 := by positivity
  have hq' : (b⁻¹)^4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hb.le)
  unfold criticalProbeLength
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ hq hq') h₀

theorem criticalProbeLength_eq (b : ℝ) (n : ℕ) :
    criticalProbeLength b n=(expandingHalfWidth b/(8*Real.pi))*(b⁻¹)^(8*n) := by
  unfold criticalProbeLength criticalBaseLowerWidth
  rw [show 8*n=4*n+4*n by omega,pow_add,pow_mul]
  ring

def ScheduledLayer.closedFutureExclusions {b α σ : ℝ} {hb : 0 < b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0)
    (path : (j : ℕ)→Fin (X.run P j).count) (τ : ℝ) (j : ℕ) : Set UnitAddCircle :=
  let D (j : ℕ) := ((X.run P j).interval (path j)).state
  ⋃ k : ℕ, twoSidedBaseWindow (closure ((D (j+k)).current τ)) (α:UnitAddCircle) (D (j+k+1)).next

def ScheduledLayer.futureExclusions {b α σ : ℝ} {hb : 0 < b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0)
    (path : (j : ℕ)→Fin (X.run P j).count) (τ : ℝ) (j : ℕ) : Set UnitAddCircle :=
  let D (j : ℕ) := ((X.run P j).interval (path j)).state
  ⋃ k : ℕ, twoSidedBaseWindow ((D (j+k)).current τ) (α:UnitAddCircle) (D (j+k+1)).next

theorem twoSidedBaseWindow_measurable (I : Set UnitAddCircle) (hI : MeasurableSet I)
    (ω : UnitAddCircle) (m : ℕ) :
    MeasurableSet (twoSidedBaseWindow I ω m) :=
  MeasurableSet.iUnion fun _ => hI.preimage ((continuous_id.add continuous_const).measurable)

theorem twoSidedBaseWindow_ae_congr {I J : Set UnitAddCircle}
    (h : I =ᵐ[(volume : Measure UnitAddCircle)] J) (ω : UnitAddCircle) (m : ℕ) :
    twoSidedBaseWindow I ω m =ᵐ[(volume : Measure UnitAddCircle)] twoSidedBaseWindow J ω m := by
  unfold twoSidedBaseWindow
  have hall := ae_all_iff.2 (fun k : Fin (2*m+3) =>
    (measurePreserving_add_right volume (((k.val:ℤ)-(m+1:ℕ)) • ω)).quasiMeasurePreserving.preimage_ae_eq h)
  filter_upwards [hall] with θ hθ
  change (θ∈⋃ k : Fin (2*m+3), (fun x : UnitAddCircle => x+((k.val:ℤ)-(m+1:ℕ)) • ω) ⁻¹' I) =
    (θ∈⋃ k : Fin (2*m+3), (fun x : UnitAddCircle => x+((k.val:ℤ)-(m+1:ℕ)) • ω) ⁻¹' J)
  rw [mem_iUnion,mem_iUnion]
  exact propext (exists_congr fun k => Iff.of_eq (hθ k))

theorem ScheduledLayer.futureExclusions_measurable {b α σ : ℝ} {hb : 0 < b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier) (j : ℕ) :
    MeasurableSet (X.futureExclusions P path τ j) := by
  apply MeasurableSet.iUnion
  intro k
  exact twoSidedBaseWindow_measurable _
    ((((X.run P (j+k)).interval (path (j+k))).state.history.motion.open_region τ (hPath (j+k))).measurableSet) _ _

theorem ScheduledLayer.closedFutureExclusions_measurable {b α σ : ℝ} {hb : 0 < b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) (τ : ℝ)
    (path : (j : ℕ)→Fin (X.run P j).count) (j : ℕ) :
    MeasurableSet (X.closedFutureExclusions P path τ j) := by
  apply MeasurableSet.iUnion
  intro k
  exact twoSidedBaseWindow_measurable _ isClosed_closure.measurableSet _ _

theorem ScheduledLayer.closedFutureExclusions_ae_eq {b α σ : ℝ} {hb : 0 < b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier) (j : ℕ) :
    X.closedFutureExclusions P path τ j =ᵐ[(volume : Measure UnitAddCircle)] X.futureExclusions P path τ j := by
  unfold ScheduledLayer.closedFutureExclusions ScheduledLayer.futureExclusions
  have hall := ae_all_iff.2 (fun k : ℕ => twoSidedBaseWindow_ae_congr
    ((((X.run P (j+k)).interval (path (j+k))).state.history.motion).closure_ae_eq (hPath (j+k)))
    (α:UnitAddCircle) ((X.run P (j+k+1)).interval (path (j+k+1))).state.next)
  filter_upwards [hall] with θ hθ
  let D (u : ℕ) := ((X.run P u).interval (path u)).state
  change (θ∈⋃ k : ℕ, twoSidedBaseWindow (closure ((D (j+k)).current τ)) (α:UnitAddCircle) (D (j+k+1)).next) =
    (θ∈⋃ k : ℕ, twoSidedBaseWindow ((D (j+k)).current τ) (α:UnitAddCircle) (D (j+k+1)).next)
  rw [mem_iUnion,mem_iUnion]
  exact propext (exists_congr fun k => Iff.of_eq (hθ k))

private theorem eventual_power_bound_for_returns (b C : ℝ) (hb : 1<b) (hC : 0<C)
    (n : ℕ→ℕ) (hn : Tendsto n atTop atTop) :
    ∀ᶠ j in atTop, 256*(b⁻¹)^(8*n j)<C := by
  have hb₀ : 0<b := by linarith
  have hq : (b⁻¹)^8<1 := pow_lt_one₀ (by positivity) ((inv_lt_one₀ hb₀).2 hb) (by decide)
  have hT := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (b⁻¹)^8) hq).comp
    hn).const_mul (256:ℝ))
  rw [mul_zero] at hT
  have h := hT.eventually (gt_mem_nhds hC)
  simpa only [Function.comp_apply,pow_mul] using h

private theorem probe_exceeds_tail_numeric (b : ℝ) (hb : 1<b) (n m : ℕ)
    (hH : 16*n ≤ m/4) (hsmall : 256*(b⁻¹)^(8*n)<expandingHalfWidth b/(8*Real.pi)) :
    256*(b⁻¹)^(m/4)<criticalProbeLength b n := by
  have hb₀ : 0<b := by linarith
  have hq₁ : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb.le
  calc
    _ ≤ 256*(b⁻¹)^(16*n) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) hq₁ hH) (by norm_num)
    _ = (256*(b⁻¹)^(8*n))*(b⁻¹)^(8*n) := by
      rw [show 16*n=8*n+8*n by omega,pow_add,mul_assoc]
    _ < (expandingHalfWidth b/(8*Real.pi))*(b⁻¹)^(8*n) :=
      mul_lt_mul_of_pos_right hsmall (by positivity)
    _ = _ := (criticalProbeLength_eq b n).symm

set_option maxHeartbeats 700000 in
/-- At every sufficiently late level, all the future scheduled
windows together have measure less than the allowed probe size,
which is much less than the length of each current component. -/
theorem ScheduledLayer.path_futureExclusions_lt_probe {b α σ : ℝ} {hb : 0 < b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier)
    (hNext : ∀ j, ((X.run P j).interval (path j)).state.IsChild
      ((X.run P (j+1)).interval (path (j+1))).state) :
    let D (j : ℕ) := ((X.run P j).interval (path j)).state
    ∀ᶠ j in atTop,
      volume (X.closedFutureExclusions P path τ (j+1))<ENNReal.ofReal (criticalProbeLength b (D j).next) := by
  dsimp only
  let D (j : ℕ) := ((X.run P j).interval (path j)).state
  let n (j : ℕ) := (D j).next
  have hb₁ : 1<b := by have := P.base; linarith
  have hN : Tendsto n atTop atTop := (X.path_limit_overlap P path hPath hNext).1
  have hC : 0<expandingHalfWidth b/(8*Real.pi) := by have := expandingHalfWidth_pos b hb₁; positivity
  filter_upwards [eventual_power_bound_for_returns b _ hb₁ hC n hN] with j hj
  have hK : 1 ≤ scaleGapMultiplier j := by unfold scaleGapMultiplier; exact Nat.succ_le_of_lt (by positivity)
  have hOld : 2*n j ≤ squareHorizon A (j+1) :=
    (Nat.mul_le_mul_right (n j) (by omega : 2 ≤ 2*scaleGapMultiplier j)).trans (D j).time.2
  have hNew : 32*squareHorizon A (j+1) ≤ n (j+1) :=
    (squareHorizon_return_lower A (j+1) P.horizon).trans (D (j+1)).time.1
  have hM : 16*n j ≤ n (j+1)/4 := by omega
  have hReal := probe_exceeds_tail_numeric b hb₁ (n j) (n (j+1)) hM hj
  have hTail : volume (X.futureExclusions P path τ (j+1)) ≤ ENNReal.ofReal (256*(b⁻¹)^(n (j+1)/4)) :=
    X.path_base_window_tail P path hPath (j+1)
  rw [measure_congr (X.closedFutureExclusions_ae_eq P path hPath (j+1))]
  exact hTail.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (criticalProbeLength_pos b hb₁ _)).2 hReal)

private theorem measure_sdiff_pos_of_lt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {S T : Set X} (h : μ T<μ S) : 0<μ (S\T) := by
  by_contra! hn
  have hz : μ (S\T)=0 := nonpos_iff_eq_zero.mp hn
  have hSub : S⊆(S\T)∪T := fun x hx => by
    by_cases ht : x∈T
    · exact Or.inr ht
    · exact Or.inl ⟨hx,ht⟩
  have hu := (measure_mono (μ := μ) hSub).trans (measure_union_le (μ := μ) (S\T) T)
  rw [hz,zero_add] at hu
  exact h.not_ge hu

/-- Any translated subinterval in the fundamental lift with the
required probe length contains a positive-measure set of base
points outside the future exclusions. -/
theorem clean_projected_probe_pos {T : Set UnitAddCircle} {l r ε a : ℝ}
    (hI : Ioo l r⊆Ioc a (a+1)) (hε : ε ≤ r-l)
    (hTail : volume T<ENNReal.ofReal ε) (ω : UnitAddCircle) :
    0<volume (((fun θ : UnitAddCircle => θ+ω) ⁻¹' (((↑) : ℝ→UnitAddCircle) '' Ioo l r))\T) := by
  have hO : IsOpen (((↑) : ℝ→UnitAddCircle) '' Ioo l r) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  apply measure_sdiff_pos_of_lt
  rw [(measurePreserving_add_right volume ω).measure_preimage hO.measurableSet.nullMeasurableSet,
    volume_projected_Ioo a l r hI]
  exact hTail.trans_le (ENNReal.ofReal_le_ofReal hε)

#print axioms volume_projected_Ioo
#print axioms MovingCriticalData.fundamental_open_lift
#print axioms MovingCriticalData.closure_ae_eq
#print axioms MovingArcs.closure_region_ae_eq
#print axioms criticalProbeLength_pos
#print axioms criticalProbeLength_le_quarter
#print axioms ScheduledLayer.futureExclusions_measurable
#print axioms ScheduledLayer.closedFutureExclusions_measurable
#print axioms ScheduledLayer.closedFutureExclusions_ae_eq
#print axioms ScheduledLayer.path_futureExclusions_lt_probe
#print axioms clean_projected_probe_pos

end
end AutonomousStrange.BaseProjective
