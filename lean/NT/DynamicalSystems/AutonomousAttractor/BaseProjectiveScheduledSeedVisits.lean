import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveOpenOrbitRecovery

namespace AutonomousStrange.BaseProjective

open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section

/-- The union of windows indexed by the already recorded marks. -/
def markWindows {ι : Type*} (W : Set UnitAddCircle→ℕ→Set UnitAddCircle)
    (level : ι→Set UnitAddCircle) (size : ι→ℕ) : Set UnitAddCircle :=
  ⋃ i,W (level i) (size i)

theorem markWindows_snoc {N : ℕ} (W : Set UnitAddCircle→ℕ→Set UnitAddCircle)
    (level : Fin N→Set UnitAddCircle) (size : Fin N→ℕ) (J : Set UnitAddCircle) (s : ℕ) :
    markWindows W (Fin.snoc (α := fun _ => Set UnitAddCircle) level J) (Fin.snoc (α := fun _ => ℕ) size s) =
      markWindows W level size ∪ W J s := by
  ext θ
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    cases i using Fin.lastCases with
    | last => exact Or.inr (by simpa only [Fin.snoc_last] using hi)
    | cast i => exact Or.inl (mem_iUnion.mpr ⟨i,by simpa only [Fin.snoc_castSucc] using hi⟩)
  · rintro (h|h)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨i.castSucc,by simpa only [Fin.snoc_castSucc] using hi⟩
    · exact mem_iUnion.mpr ⟨Fin.last N,by simpa only [Fin.snoc_last] using h⟩

/-- The clean-start condition includes all the closed scheduled
windows and the initial finite prefix from the fifth certificate. -/
def ScheduledLayer.allBaseExclusions {b α σ : ℝ} {hb : 0 < b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0)
    (path : (j : ℕ)→Fin (X.run P j).count) (τ : ℝ) : Set UnitAddCircle :=
  let D := ((X.run P 0).interval (path 0)).state
  let W (J : Set UnitAddCircle) (s : ℕ) := twoSidedBaseWindow J (α:UnitAddCircle) s
  markWindows W (D.level τ) D.size ∪ (W (closure (D.parent τ)) D.next ∪ X.closedFutureExclusions P path τ 0)

/-- The full separation of the previous parent also clears a
selected forward seed from that parent's own recovery window.
Together with the mixed gaps this removes every older window. -/
theorem ScheduledMovingCell.forward_seed_avoids_parent_recovery {b α : ℝ}
    {hb₀ : 0 < b} {c : ℝ} {A M L j N : ℕ} {U : Set ℝ}
    (D : ScheduledMovingCell b α hb₀ c A M L j N U) {τ : ℝ} (hτ : τ∈U)
    (hn : 0<D.next) {θ : UnitAddCircle} (hθ : θ∈D.parent τ) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
    backPhaseOrbit p θ (D.next-1)∉forwardRecoveryWindow (closure (D.parent τ))
      (α:UnitAddCircle) D.next := by
  dsimp only
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let ω := (α:UnitAddCircle)
  rintro ⟨d,hd,hle,hy⟩
  let y := backPhaseOrbit p θ (D.next-1)-d • ω
  let k := D.next-1+d
  have hK : 1 ≤ scaleGapMultiplier j := by unfold scaleGapMultiplier; exact Nat.succ_le_of_lt (by positivity)
  have hk' : k ≤ 2*D.next := by dsimp [k]; omega
  have hk : k ≤ 2*scaleGapMultiplier j*D.next :=
    hk'.trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2*scaleGapMultiplier j))
  have hsep := noShortReturn_closure_of_separation (D.parent τ) ω (10*secondBaseDiameter b D.split)
    (mul_pos (by norm_num) (secondBaseDiameter_pos b hb₀ D.split)) _ (D.top_gap τ hτ)
  apply hsep k (by dsimp [k]; omega) hk y hy θ (subset_closure hθ)
  dsimp [y,k,backPhaseOrbit]
  rw [add_zsmul,natCast_zsmul,natCast_zsmul]
  change θ=θ-(D.next-1) • ω-d • ω+((D.next-1) • ω+d • ω)
  abel

set_option maxHeartbeats 950000 in
/-- A late clean base visit to a forward seed is a genuine visit
to the contracting seed strip for any contracting orbit started
outside the full exceptional base set. The proof applies finite
ordered recovery on a later stage containing the whole orbit
segment, and checks separately its older and newer marks. -/
theorem ScheduledLayer.path_forward_seed_visit {b α σ : ℝ} {hb : 0 < b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier)
    (hNext : ∀ j, ((X.run P j).interval (path j)).state.IsChild
      ((X.run P (j+1)).interval (path (j+1))).state) (z : Torus)
    (hz : z.2∈firstContracting b) (hzBase : z.1∉X.allBaseExclusions P path τ)
    (j k : ℕ) {θ : UnitAddCircle}
    (hθ : θ∈((X.run P j).interval (path j)).state.current τ) :
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    let s := ((X.run P (j+1)).interval (path (j+1))).state.next
    phaseOrbit p z.1 k=backPhaseOrbit p θ (s-1) →
    phaseOrbit p z.1 k∉X.closedFutureExclusions P path τ (j+1) →
    ((baseReturn p)^[k]) z∈criticalForwardSeed b p (((X.run P j).interval (path j)).state.current τ) s := by
  dsimp only
  let D (u : ℕ) := ((X.run P u).interval (path u)).state
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  let ω := (α:UnitAddCircle)
  let W (J : Set UnitAddCircle) (s : ℕ) := twoSidedBaseWindow J ω s
  let V (J : Set UnitAddCircle) (s : ℕ) := forwardRecoveryWindow J ω s
  let Win (u : ℕ) := W (closure ((D u).parent τ)) (D u).next
  let F (u : ℕ) := markWindows W ((D u).level τ) (D u).size
  let R (u : ℕ) := markWindows V ((D u).level τ) (D u).size
  let ξ := phaseOrbit p z.1 k
  intro hSeed hFuture
  change ξ=backPhaseOrbit p θ ((D (j+1)).next-1) at hSeed
  change ξ∉X.closedFutureExclusions P path τ (j+1) at hFuture
  have hTime (u : ℕ) : 32*squareHorizon A u ≤ (D u).next :=
    (squareHorizon_return_lower A u P.horizon).trans (D u).time.1
  have hA : 2 ≤ A := by have := P.horizon; omega
  have hLarge (u : ℕ) : u+1 ≤ (D u).next := by
    have hu : u+1 ≤ 2^u := Nat.lt_pow_self (by decide : 1<(2:ℕ))
    have hu' : 2^u ≤ A*2^u := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2^u) (by omega : 1 ≤ A)
    have hH := (hu.trans (hu'.trans (squareHorizon_ge_linear A u hA))).trans
      (show squareHorizon A u ≤ 32*squareHorizon A u by omega)
    exact hH.trans (hTime u)
  have hFext (u : ℕ) : F (u+1)=F u∪Win u := by
    dsimp only [F,Win]
    rw [(hNext u).level_eq,(hNext u).size_eq,markWindows_snoc]
  have hRext (u : ℕ) : R (u+1)=R u∪V (closure ((D u).parent τ)) (D u).next := by
    dsimp only [R]
    rw [(hNext u).level_eq,(hNext u).size_eq,markWindows_snoc]
  have hZ (u v : ℕ) : Win (u+v+1)⊆X.closedFutureExclusions P path τ u := by
    intro x hx
    change x∈W (closure ((D (u+v+1)).parent τ)) (D (u+v+1)).next at hx
    rw [(hNext (u+v)).parent_eq] at hx
    exact mem_iUnion.mpr ⟨v,hx⟩
  have hStartWin (u : ℕ) : z.1∉Win u := by
    intro hw
    apply hzBase
    cases u with
    | zero => exact Or.inr (Or.inl hw)
    | succ u =>
      exact Or.inr (Or.inr (hZ 0 u (by simpa only [zero_add] using hw)))
  have hStartOld (u : ℕ) : z.1∉F u := by
    induction u with
    | zero => exact fun h => hzBase (Or.inl h)
    | succ u ih =>
      rw [hFext]
      rintro (h|h)
      · exact ih h
      · exact hStartWin u h
  have hθ' : θ∈(D (j+1)).parent τ := by rw [(hNext j).parent_eq]; exact hθ
  have hSeedOld : ξ∉R (j+1) := by
    intro h
    obtain ⟨a,ha⟩ := mem_iUnion.mp h
    rw [hSeed] at ha
    exact ((D (j+1)).history.stage τ (hPath (j+1))).scheme.forward_seed_avoids_old_recovery
      (by have := hLarge (j+1); omega) hθ' a ha
  have hSeedParent : ξ∉V (closure ((D (j+1)).parent τ)) (D (j+1)).next := by
    rw [hSeed]
    exact (D (j+1)).forward_seed_avoids_parent_recovery (hPath (j+1))
      (by have := hLarge (j+1); omega) hθ'
  have hSeedAll (v : ℕ) : ξ∉R (j+1+v+1) := by
    induction v with
    | zero =>
      rw [Nat.add_zero,hRext]
      rintro (hl|hr)
      · exact hSeedOld hl
      · exact hSeedParent hr
    | succ v ih =>
      rw [Nat.add_succ (j+1) v,hRext]
      rintro (hl|hr)
      · exact ih hl
      · apply hFuture
        apply hZ (j+1) v
        exact forwardRecoveryWindow_subset_twoSided _ _ _ hr
  let u := j+1+k+1
  have hk : k ≤ (D u).next := (show k≤u+1 by dsimp only [u]; omega).trans (hLarge u)
  have hNoTop (i : ℕ) (hi : i<k) : phaseOrbit p z.1 i∉closure ((D u).parent τ) := by
    intro ht
    apply hStartWin u
    exact mem_twoSidedBaseWindow_of_shift (d := (i:ℤ)) (by omega) (by omega)
      (by simpa only [natCast_zsmul,phaseOrbit] using ht)
  have hContract := TerminalSeedScheme.forward_good_of_clean_phases b α τ P.base hb z k
    ((D u).history.stage τ (hPath u)).scheme hz
    (fun a ha => hStartOld u (mem_iUnion.mpr ⟨a,ha⟩)) hNoTop k le_rfl
    (fun a ha => hSeedAll k (mem_iUnion.mpr ⟨a,ha⟩))
  refine ⟨?_,hContract⟩
  change phaseOrbit p (((baseReturn p)^[k]) z).1 ((D (j+1)).next-1)∈(D j).current τ
  rw [baseReturn_first_iterate]
  change phaseOrbit p ξ ((D (j+1)).next-1)∈(D j).current τ
  rw [hSeed]
  simpa only [phaseOrbit,backPhaseOrbit,sub_add_cancel] using hθ

set_option maxHeartbeats 1000000 in
/-- From a conull set of base phases, any contracting start
outside the full exceptional base set visits the actual forward
seed strip over every long enough subinterval of every later
component. The same conull set works for all contracting fibers. -/
theorem ScheduledLayer.path_late_actual_seed_visits {b α σ : ℝ} {hb : 0 < b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier)
    (hNext : ∀ j, ((X.run P j).interval (path j)).state.IsChild
      ((X.run P (j+1)).interval (path (j+1))).state) :
    let D (j : ℕ) := ((X.run P j).interval (path j)).state
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    ∀ᵐ ξ ∂(volume : Measure UnitAddCircle), ξ∉X.allBaseExclusions P path τ →
      ∀ x∈firstContracting b, ∀ᶠ j in atTop, ∀ i : InitialArcLabel,
        let e := criticalProbeLength b (D j).next
        let l := (D j).history.motion.arcs.left i τ
        let r := (D j).history.motion.arcs.right i τ
        let s := (D (j+1)).next
        0 < e ∧ 4*e≤r-l ∧ ∀ u v, Ioo u v⊆Ioo l r → e≤v-u → ∃ᶠ k : ℕ in atTop,
          ((baseReturn p)^[k]) (ξ,x)∈criticalForwardSeed b p ((D j).current τ) s ∧
          phaseOrbit p ξ k+(s-1) • (α:UnitAddCircle)∈((↑) : ℝ→UnitAddCircle) '' Ioo u v := by
  dsimp only
  let D (j : ℕ) := ((X.run P j).interval (path j)).state
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  have hLate := X.path_late_clean_base_visits P path hPath hNext
  filter_upwards [hLate] with ξ hξ hz x hx
  filter_upwards [hξ] with j hJ i
  let l := (D j).history.motion.arcs.left i τ
  let r := (D j).history.motion.arcs.right i τ
  let s := (D (j+1)).next
  obtain ⟨he,hew,hProbe⟩ := hJ i
  refine ⟨he,hew,?_⟩
  intro u v huv hLen
  have hProbe' := hProbe u v huv hLen ((s-1) • (α:UnitAddCircle))
  apply hProbe'.mono
  intro k hk
  let φ := phaseOrbit p ξ k+(s-1) • (α:UnitAddCircle)
  have hp : φ∈((↑) : ℝ→UnitAddCircle) '' Ioo u v := hk.1
  have hp' : φ∈(D j).current τ := by
    rw [(D j).history.motion.cover (hPath j)]
    exact mem_iUnion.mpr ⟨i,image_mono huv hp⟩
  have heq : phaseOrbit p ξ k=backPhaseOrbit p φ (s-1) := by
    change phaseOrbit p ξ k =
      phaseOrbit p ξ k+(s-1) • (α:UnitAddCircle)-(s-1) • (α:UnitAddCircle)
    rw [add_sub_cancel_right]
  exact ⟨X.path_forward_seed_visit P path hPath hNext (ξ,x) hx hz j k hp' heq hk.2,hp⟩

#print axioms markWindows_snoc
#print axioms ScheduledMovingCell.forward_seed_avoids_parent_recovery
#print axioms ScheduledLayer.path_forward_seed_visit
#print axioms ScheduledLayer.path_late_actual_seed_visits

end
end AutonomousStrange.BaseProjective
