import NT.DynamicalSystems.BasinCrisis.PhysicalBasinContactTransport
import NT.DynamicalSystems.BasinCrisis.SupportedStableTransport

namespace BasinCrisis

open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section

def movingBarrierQuotientHomeomorph {l : ℝ→ℝ} (hl : Periodic l 1) (hc : ContDiff ℝ 2 l) :
    State ≃ₜ State where
  toFun := movingBarrierUnshiftQuotient l
  invFun := movingBarrierShiftQuotient l
  left_inv := movingBarrierQuotient_left hl
  right_inv := movingBarrierQuotient_right hl
  continuous_toFun := movingBarrierUnshiftQuotient_continuous hl hc
  continuous_invFun := movingBarrierShiftQuotient_continuous hl hc

theorem movingBarrierQuotientHomeomorph_image_upper {l : ℝ→ℝ}
    (hl : Periodic l 1) (hc : ContDiff ℝ 2 l) :
    movingBarrierQuotientHomeomorph hl hc '' upperBand = movingUpperBand l := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    change movingBarrierShiftQuotient l (movingBarrierUnshiftQuotient l p)∈upperBand
    rwa [movingBarrierQuotient_left hl]
  · intro hq
    exact ⟨movingBarrierShiftQuotient l q,hq,movingBarrierQuotient_right hl q⟩

theorem movingBarrierQuotientHomeomorph_image_open {l : ℝ→ℝ}
    (hl : Periodic l 1) (hc : ContDiff ℝ 2 l) :
    movingBarrierQuotientHomeomorph hl hc '' openSlab 0 highTop = movingUpperOpen l := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    change movingBarrierShiftQuotient l (movingBarrierUnshiftQuotient l p)∈openSlab 0 highTop
    rwa [movingBarrierQuotient_left hl]
  · intro hq
    exact ⟨movingBarrierShiftQuotient l q,hq,movingBarrierQuotient_right hl q⟩

theorem movingBarrierQuotientHomeomorph_inverse_quasiMeasurePreserving {l : ℝ→ℝ}
    (hl : Periodic l 1) (hc : ContDiff ℝ 2 l) :
    Measure.QuasiMeasurePreserving (movingBarrierQuotientHomeomorph hl hc).symm
      (volume : Measure State) volume :=
  quotientPhysicalLift_inverse_quasiMeasurePreserving
    (movingBarrierUnshift_exactDeck hl) (movingBarrierShift_exactDeck hl)
    ((barrierUnshift_contDiff (movingBarrierGraph_contDiff hc)).differentiable (by norm_num))
    (barrierShift_contDiff (movingBarrierGraph_contDiff hc)).continuous
    (fun p => by simp [barrierShift,barrierUnshift]) (fun p => by simp [barrierShift,barrierUnshift])

theorem physicalDeck_comp {F G : LiftState→LiftState} {m n : ℤ}
    (hF : ExactPhysicalDeck F m) (hG : ExactPhysicalDeck G n) :
    ExactPhysicalDeck (F∘G) (m*n) := by
  intro j l p
  simp only [Function.comp_apply]
  rw [hG j l p,hF (n*j) l (G p),mul_assoc]

theorem moving_barrier_conj_exact_deck {L : LiftState→LiftState} {degree : ℤ}
    (hD : ExactPhysicalDeck L degree) {l : ℝ→ℝ} (hl : Periodic l 1) :
    ExactPhysicalDeck (barrierShift (movingBarrierGraph l) ∘ L ∘ barrierUnshift (movingBarrierGraph l)) degree := by
  simpa only [one_mul,mul_one] using physicalDeck_comp (movingBarrierShift_exactDeck hl)
    (physicalDeck_comp hD (movingBarrierUnshift_exactDeck hl))

theorem moving_barrier_quotient_semiconj {L : LiftState→LiftState} {degree : ℤ}
    (hD : ExactPhysicalDeck L degree) {l : ℝ→ℝ} (hl : Periodic l 1) (hc : ContDiff ℝ 2 l) :
    Semiconj (movingBarrierQuotientHomeomorph hl hc)
      (quotientPhysicalLift (barrierShift (movingBarrierGraph l) ∘ L ∘ barrierUnshift (movingBarrierGraph l)))
      (quotientPhysicalLift L) := by
  apply quotientPhysicalLift_conjugacy (movingBarrierUnshift_exactDeck hl)
    (moving_barrier_conj_exact_deck hD hl) hD
  intro p
  simp [barrierShift,barrierUnshift,Function.comp_apply]

private theorem homeomorph_inverse_semiconj {X : Type*} [TopologicalSpace X]
    (A : X ≃ₜ X) {F G : X→X} (h : Semiconj A F G) : Semiconj A.symm G F := by
  intro p
  apply A.injective
  rw [A.apply_symm_apply,h (A.symm p),A.apply_symm_apply]

theorem Homeomorph.image_forwardClusterSet_semiconj {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (A : X ≃ₜ X) {F G : X→X} (h : Semiconj A F G) (p : X) :
    A '' forwardClusterSet F p = forwardClusterSet G (A p) := by
  have hf {T U : X→X} (B : X ≃ₜ X) (hs : Semiconj B T U) {x y : X}
      (hy : y∈forwardClusterSet T x) : B y∈forwardClusterSet U (B x) := by
    change MapClusterPt y atTop (fun n : ℕ => (T^[n]) x) at hy
    have ht := hy.continuousAt_comp B.continuous.continuousAt
    change MapClusterPt (B y) atTop (fun n : ℕ => (U^[n]) (B x))
    have he : B ∘ (fun n : ℕ => (T^[n]) x) = fun n : ℕ => (U^[n]) (B x) :=
      funext fun n => hs.iterate_right n x
    rwa [←he]
  ext q
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hf A h hy
  · intro hq
    refine ⟨A.symm q,?_,A.apply_symm_apply q⟩
    simpa only [A.symm_apply_apply] using hf A.symm (homeomorph_inverse_semiconj A h) hq

theorem Homeomorph.image_support_map {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (A : X ≃ₜ X) (m : Measure X) :
    A '' m.support = (m.map A).support := by
  apply (mapsTo_iff_image_subset.mp (support_mapsTo_map A.continuous m)).antisymm
  intro z hz
  refine ⟨A.symm z,?_,A.apply_symm_apply z⟩
  rw [Measure.support_eq_forall_isOpen] at hz ⊢
  intro U hU hOpen
  have hAU : IsOpen (A '' U) := A.isOpenMap _ hOpen
  have he := hz (A '' U) (mem_image_of_mem A hU |> fun h => A.apply_symm_apply z ▸ h) hAU
  rwa [Measure.map_apply A.continuous.measurable hAU.measurableSet,preimage_image_eq _ A.injective] at he

/-- An inverse that preserves volume-null sets transports the
full-volume basin, the weak limit, and the common forward support. -/
theorem physical_supported_basin_change_coordinates
    (A : State ≃ₜ State) {F G : State→State} (hConj : Semiconj A F G)
    (hG : Continuous G)
    (hA : Measure.QuasiMeasurePreserving A.symm (volume : Measure State) volume)
    {m : ProbabilityMeasure State} (hErg : Ergodic F (m : Measure State))
    {B : Set State} (hB : MeasurableSet B)
    (hAE : ∀ᵐ x ∂((volume : Measure State).restrict B),
      x∈forwardBasin F m ∧ forwardClusterSet F x=(m : Measure State).support) :
    let m' := m.map A.continuous.measurable.aemeasurable
    Ergodic G (m' : Measure State) ∧
    (m' : Measure State).support=A '' (m : Measure State).support ∧
    ∀ᵐ y ∂((volume : Measure State).restrict (A '' B)),
      y∈forwardBasin G m' ∧ forwardClusterSet G y=(m' : Measure State).support := by
  dsimp only
  let m' := m.map A.continuous.measurable.aemeasurable
  have hMP : MeasurePreserving A (m : Measure State) (m' : Measure State) := ⟨A.continuous.measurable,rfl⟩
  have hS : A '' (m : Measure State).support=(m' : Measure State).support :=
    Homeomorph.image_support_map A _
  refine ⟨hMP.ergodic_of_ergodic_semiconj hErg hG.measurable hConj,hS.symm,?_⟩
  have he : A '' B = A.symm ⁻¹' B := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change A.symm (A x) ∈ B
      rwa [A.symm_apply_apply]
    · intro hy
      exact ⟨A.symm y,hy,A.apply_symm_apply y⟩
  have hmeas : MeasurableSet (A '' B) := by rw [he]; exact hA.measurable hB
  apply (ae_restrict_iff' hmeas).mpr
  have ht := hA.ae ((ae_restrict_iff' hB).mp hAE)
  filter_upwards [ht] with y hy hyB
  rw [he] at hyB
  obtain ⟨hY,hC⟩ := hy hyB
  have hb := forwardBasin_map_semiconj A.continuous hConj hY
  have hc := Homeomorph.image_forwardClusterSet_semiconj A hConj (A.symm y)
  rw [hC,hS,A.apply_symm_apply] at hc
  rw [A.apply_symm_apply] at hb
  exact ⟨hb,hc.symm⟩

#print axioms moving_barrier_quotient_semiconj
#print axioms physical_supported_basin_change_coordinates

end
end BasinCrisis
