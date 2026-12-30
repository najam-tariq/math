import NT.DynamicalSystems.BasinCrisis.ActualMovingBasinBoundary
import NT.DynamicalSystems.BasinCrisis.QuarterSaddleContinuation
import NT.DynamicalSystems.BasinCrisis.NoRotationFactor

namespace BasinCrisis

open Set Function Real
open scoped Topology
noncomputable section

theorem fixed_point_mem_trapCore {X : Type*} {F : X→X} {B : Set X} {p : X}
    (hp : p∈B) (hf : F p=p) : p∈trapCore F B := by
  have h (n : ℕ) : (F^[n]) p=p := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih,hf]
  exact mem_trapCore.mpr (fun n => ⟨p,hp,h n⟩)

theorem trapCore_no_irrational_factor_of_fixed_point {X : Type*} {F : X→X} {B : Set X} {p : X}
    (hp : p∈B) (hf : F p=p) {α : ℝ} (hα : Irrational α) (factor : X→Circle) :
    ¬∀ q∈trapCore F B, factor (F q)=factor q+(α:Circle) := by
  intro h
  have he := h p (fixed_point_mem_trapCore hp hf)
  rw [hf] at he
  have hzero : (α:Circle)=0 := add_left_cancel (he.symm.trans (add_zero _).symm)
  exact irrational_period_exclusion hα (by norm_num : 0<(1:ℕ)) (by simpa using hzero)

private theorem moving_upper_open_contains_lift_of_clearance
    {l : ℝ→ℝ} (hl : Periodic l 1) {p : LiftState}
    (hp : |l p.2.1| < min p.2.2 (highTop-p.2.2)) :
    liftProjection p∈movingUpperOpen l := by
  change (movingBarrierShiftQuotient l (liftProjection p)).2.2∈Ioo 0 highTop
  unfold movingBarrierShiftQuotient
  rw [←quotientPhysicalLift_semiconj (movingBarrierShift_exactDeck hl)]
  change p.2.2-movingBarrierGraph l (p.1,p.2.1) ∈ Ioo 0 highTop
  have hgraph : |movingBarrierGraph l (p.1,p.2.1)| ≤ |l p.2.1| := by
    rw [movingBarrierGraph,abs_mul]
    exact (mul_le_mul_of_nonneg_right (movingBarrierProfile_abs_global _) (abs_nonneg _)).trans_eq
      (one_mul _)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (hgraph.trans_lt hp)
  have hlower := (abs_lt.mp h2).1
  have hupper := (abs_lt.mp h1).2
  exact ⟨by linarith,by linarith⟩

/-- The continued reference fixed point stays strictly in the
moving upper trap when its barrier slope is small relative
to the interior height clearance. The same point excludes a
global irrational rotation factor, without any regularity
hypothesis on the proposed factor. -/
theorem moving_upper_core_no_irrational_factor_near_reference
    {δ ν ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ ≤ 1/8) (hν : 0<ν) (hν' : ν<δ/(4*π))
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z| ≤ B₀)
    (hμ : μ ≤ 0) (hμρ : |μ| ≤ ρ) {k : ℕ} (hk : 0 < k) :
    ∃ u>0, ∃ τ>0, ∀ (l : ℝ→ℝ), Periodic l 1 → (∀ θ, |l θ|≤u) →
      ∀ L : LiftState→LiftState,
        ContDiff ℝ 2 L → ExactPhysicalDeck L (4*(k:ℤ)+1) →
        UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop τ →
        ∃ p∈movingUpperOpen l, quotientPhysicalLift L p=p ∧
          ∀ {α : ℝ}, Irrational α → ∀ factor : State→Circle,
            ¬∀ q∈trapCore (quotientPhysicalLift L) (movingUpperBand l),
              factor (quotientPhysicalLift L q)=factor q+(α:Circle) := by
  obtain ⟨D,hD⟩ := nearby_quarter_fixed_point P hδ hδ' hν hν' hεB hB₀ hμ hμρ hk
  let c := min D.p.2.2 (highTop-D.p.2.2)
  have hc : 0<c := lt_min D.height_interior.1 (sub_pos.mpr D.height_interior.2)
  let U := (fun q : LiftState => q.2.2) ⁻¹' Ioo (c/2) (highTop-c/2)
  have hU : IsOpen U := isOpen_Ioo.preimage (continuous_snd.snd)
  have hDl : c≤D.p.2.2 := min_le_left _ _
  have hDr : c≤highTop-D.p.2.2 := min_le_right _ _
  have hHalf := half_lt_self hc
  have hDp : D.p∈U := by
    change D.p.2.2∈Ioo (c/2) (highTop-c/2)
    refine ⟨hHalf.trans_le hDl,?_⟩
    simpa only [sub_sub_cancel] using sub_lt_sub_left (hHalf.trans_le hDr) highTop
  obtain ⟨a,ha,hball⟩ := Metric.isOpen_iff.mp hU D.p hDp
  obtain ⟨s,τ,_,hsa,hτ,hPersist⟩ := hD a ha
  refine ⟨c/2,half_pos hc,τ,hτ,fun l hl hℓ L hL hDeck hNear => ?_⟩
  obtain ⟨q,hq,_,_,hFix,_⟩ := hPersist L (quotientPhysicalLift L) hL
    (quotientPhysicalLift_semiconj hDeck) hNear
  have hqC : q.2.2 ∈ Ioo (c/2) (highTop-c/2) :=
    hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hq).trans_lt hsa))
  have hqH : c/2 < highTop-q.2.2 := by
    simpa only [sub_sub_cancel] using sub_lt_sub_left hqC.2 highTop
  have hqU := moving_upper_open_contains_lift_of_clearance hl
    ((hℓ q.2.1).trans_lt (lt_min hqC.1 hqH))
  refine ⟨liftProjection q,hqU,hFix,fun hα factor => ?_⟩
  exact trapCore_no_irrational_factor_of_fixed_point (movingUpperOpen_subset l hqU) hFix hα factor

namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

variable {s α D : ℝ} {x : NewtonLimitState s}

/-- A fixed point found in the actual normalized upper trap
belongs to the upper core of the original physical map and
excludes a global irrational rotation factor there. -/
theorem actual_physical_core_no_irrational_factor_of_fixed_point
    (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α)≤D) (hSmall : newtonAxisJetFactor 3 s*D≤1/2)
    (L : PhysicalSheetInput→LiftState) {g : PhysicalSheetCenter→ℝ}
    (hg : ContDiff ℝ 3 g) (hgDeck : ∀ z, g (z+physicalSheetPhaseDeck)=g z)
    (k : ℤ) (hX : ∀ p, L (p+(0,1))=L p+((k:ℝ),0,0))
    (hΘ : ∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0))
    (μ : ℝ) (l : ℝ→ℝ) {p : State} (hα : Irrational α) (factor : State→Circle) :
    let F := quotientPhysicalLift (Y.frozenNormalizedLift hs hd hRoom L g μ)
    let G := quotientPhysicalLift (barrierFixedMap (μ,Y.criticalAngleParameter) (physicalSheetMap L))
    let P := Y.physicalQuotientNormalization hs hd hReal hRoom hSmall hg hgDeck μ
    p∈movingUpperBand l → F p=p →
      ¬∀ q∈trapCore G (P '' movingUpperBand l), factor (G q)=factor q+(α:Circle) := by
  dsimp only
  intro hp hf
  let P := Y.physicalQuotientNormalization hs hd hReal hRoom hSmall hg hgDeck μ
  have hP := Y.physicalQuotientNormalization_semiconj hs hd hReal hRoom hSmall hg hgDeck μ L k hX hΘ
  exact trapCore_no_irrational_factor_of_fixed_point (mem_image_of_mem P hp)
    (((hP p).symm).trans (congrArg P hf)) hα factor

#print axioms actual_physical_core_no_irrational_factor_of_fixed_point

end NewtonLimitState.AnalyticRead
end CoupledNewtonData

#print axioms trapCore_no_irrational_factor_of_fixed_point
#print axioms moving_upper_core_no_irrational_factor_near_reference

end
end BasinCrisis
