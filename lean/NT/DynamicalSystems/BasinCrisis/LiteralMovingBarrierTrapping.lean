import NT.DynamicalSystems.BasinCrisis.MovingBarrierTrappingBudgets
import NT.DynamicalSystems.BasinCrisis.PhysicalSheetHeightCurvature

namespace BasinCrisis

open Set Real
noncomputable section

theorem referenceRealLift_horizontal_second_height (k : ℕ) (δ ν ε η : ℝ)
    (p : BarrierRealState) :
    (sheetSecond (referenceRealLift k δ ν ε η 0) p barrierHorizontalUnit barrierHorizontalUnit).2.2 =
      ε*η*(2*Real.pi)^2*Real.cos ((2*Real.pi)*p.1) := by
  let F := referenceRealLift k δ ν ε η 0
  let v (x : ℝ) : BarrierRealState := (x,p.2)
  let u : ℝ→BarrierRealState := fun _ => barrierHorizontalUnit
  have hF : ContDiff ℝ 2 F := referenceRealLift_contDiff k δ ν ε η 0
  have hv (z : ℝ) : HasDerivAt v (u z) z :=
    (hasDerivAt_id z).prodMk (hasDerivAt_const z p.2)
  have h₁ := barrier_read_along_curve_deriv_hasDerivAt hF barrierHeightRead hv
    (hasDerivAt_const p.1 (barrierHorizontalUnit : BarrierRealState))
  have hh := h₁.deriv
  change deriv (deriv (fun z => (F (z,p.2)).2.2)) p.1 =
    barrierHeightRead (sheetSecond F p barrierHorizontalUnit barrierHorizontalUnit+
      fderiv ℝ F p (0:BarrierRealState)) at hh
  rw [map_zero,add_zero] at hh
  let q : PhysicalSheetInput := ((p.2,(0,ν)),p.1)
  have h := physicalReference_horizontal_height_curvature k δ ε η q
  rw [physicalHorizontalHeightCurvature_eq_deriv
    (physicalSheetMap_contDiff (physicalReferenceFamily_contDiff k δ ε η 2))] at h
  change deriv (deriv (fun z => (F (z,p.2)).2.2)) p.1 = _ at h
  exact hh.symm.trans h

/-- All three critical moving-band inequalities hold under a
single sufficiently small normalized jet error. The chosen radius
is independent of the particular perturbed map and slope. -/
theorem literal_reference_small_error_critical_trapping_uniform_angle
    (k : ℕ) (δ : ℝ) {ε η ρ D B M c K : ℝ}
    (param : GoodParameters ε η ρ) (hεD : ε*D<1)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hD : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤D) :
    ∃ r e₀ : ℝ, 0<r ∧ r≤1/6 ∧ 0<e₀ ∧
      ∀ (ν : ℝ) {F : BarrierRealState→BarrierRealState} {α : ℝ}
        (hAxis : CriticalBarrierAxis F α) (hF : ContDiff ℝ 2 F) {l : ℝ→ℝ}
        (hl : ContDiff ℝ 2 l)
        (hSlope : ∀ θ, movingBarrierMultiplier F θ*l (θ+α)=l θ+movingBarrierForcing F θ)
        {e : ℝ} (he : e∈Icc 0 e₀),
        (∀ θ, |l θ|≤K*e) → (∀ θ, |deriv l θ|≤K*e) → (∀ θ, |deriv (deriv l) θ|≤c) →
        (∀ θ z, |z|≤r → ‖fderiv ℝ F (movingBarrierBottomInput l θ z)‖≤B) →
        (∀ θ z, |z|≤r → ‖sheetSecond F (movingBarrierBottomInput l θ z)‖≤M) →
        (∀ θ z, |z|≤r → let p := movingBarrierBottomInput l θ z
          ‖sheetSecond F p-sheetSecond (referenceRealLift k δ ν ε η 0) p‖≤e) →
        (∀ x θ w, |x|≤1/2 → w∈Icc 0 highTop →
          let p := barrierUnshift (movingBarrierGraph l) (x,θ,w)
          ‖F p-referenceRealLift k δ ν ε η 0 p‖≤e) →
        (∀ x θ w, |x|≤1/2 → w∈Icc 0 highTop →
          let p := barrierUnshift (movingBarrierGraph l) (x,θ,w)
          ‖fderiv ℝ F p-fderiv ℝ (referenceRealLift k δ ν ε η 0) p‖≤e) →
        (∃ q : ℝ, 0<q ∧ ∀ x θ, |x|≤1/2 → q*x^2≤ shiftedFeedbackHeight F (movingBarrierGraph l) x θ 0) ∧
        ∀ x θ w, |x|≤1/2 → w∈Icc 0 highTop →
          shiftedFeedbackHeight F (movingBarrierGraph l) x θ w∈Ico 0 highTop ∧
          (shiftedFeedbackHeight F (movingBarrierGraph l) x θ w=0 ↔ x=0 ∧ w=0) := by
  obtain ⟨r,e₀,hr,hr₁,he₀,hBudget⟩ := exists_movingBarrier_trapping_budgets param hεD hB hM hc hK
  refine ⟨r,e₀,hr,hr₁,he₀,?_⟩
  intro ν F α hAxis hF l hl hSlope e he hℓ hℓ₁ hℓ₂ hF₁ hF₂ hNear₂ h0 h1
  let ref := referenceRealLift k δ ν ε η 0
  let κ := ε*η*(2*Real.pi)^2/2-e
  have hκ (θ z : ℝ) (hz : |z|≤r) :
      κ ≤ (sheetSecond F (movingBarrierBottomInput l θ z) barrierHorizontalUnit barrierHorizontalUnit).2.2 := by
    let p := movingBarrierBottomInput l θ z
    let u := barrierHorizontalUnit
    let W := sheetSecond F p-sheetSecond ref p
    have hu : ‖u‖=1 := by norm_num [u,barrierHorizontalUnit,Prod.norm_def]
    have hWa := W.le_opNorm u
    have hWb := (W u).le_opNorm u
    rw [hu,mul_one] at hWa hWb
    have hE := (norm_snd_le (W u u).2).trans
      ((norm_snd_le (W u u)).trans (hWb.trans (hWa.trans (hNear₂ θ z hz))))
    change ‖(W u u).2.2‖≤e at hE
    rw [Real.norm_eq_abs,show (W u u).2.2=(sheetSecond F p u u).2.2-(sheetSecond ref p u u).2.2 from rfl] at hE
    rw [referenceRealLift_horizontal_second_height] at hE
    have hp : p.1=z := rfl
    have hcos : 1/2 ≤ Real.cos ((2*Real.pi)*z) := by
      have hπ : 0≤2*Real.pi := by positivity
      have hb := mul_le_mul_of_nonneg_left (hz.trans hr₁) hπ
      have hc' : |(2*Real.pi)*z| ≤ Real.pi/3 := by
        rw [abs_mul,abs_of_nonneg hπ]
        exact hb.trans_eq (by ring)
      have hh := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos] : Real.pi/3≤Real.pi) hc'
      rwa [Real.cos_abs,Real.cos_pi_div_three] at hh
    have hpos : 0≤ε*η*(2*Real.pi)^2 := by positivity [param.positive_step,param.positive_forcing]
    have hh := mul_le_mul_of_nonneg_left hcos hpos
    rw [hp] at hE
    change κ≤(sheetSecond F p u u).2.2
    dsimp [κ]
    linarith only [(abs_le.mp hE).1,hh]
  have hbud := hBudget e he
  exact reference_margin_shifted_trapping F k δ ν param hAxis hF hl hSlope hr
    (hr₁.trans (by norm_num)) (mul_nonneg hK he.1) hbud.shift (mul_nonneg hK he.1) hc hB hM
    hℓ hℓ₁ hℓ₂ hF₁ hF₂ hκ hD hbud.far hbud.top hbud.vertical h0 h1 hbud.curved

/-- All three critical moving-band inequalities hold under a
single sufficiently small normalized jet error. The chosen radius
is independent of the particular perturbed map and slope. -/
theorem literal_reference_small_error_critical_trapping
    (k : ℕ) (δ ν : ℝ) {ε η ρ D B M c K : ℝ}
    (param : GoodParameters ε η ρ) (hεD : ε*D<1)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hD : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤D) :
    ∃ r e₀ : ℝ, 0<r ∧ r≤1/6 ∧ 0<e₀ ∧
      ∀ {F : BarrierRealState→BarrierRealState} {α : ℝ}
        (hAxis : CriticalBarrierAxis F α) (hF : ContDiff ℝ 2 F) {l : ℝ→ℝ}
        (hl : ContDiff ℝ 2 l)
        (hSlope : ∀ θ, movingBarrierMultiplier F θ*l (θ+α)=l θ+movingBarrierForcing F θ)
        {e : ℝ} (he : e∈Icc 0 e₀),
        (∀ θ, |l θ|≤K*e) → (∀ θ, |deriv l θ|≤K*e) → (∀ θ, |deriv (deriv l) θ|≤c) →
        (∀ θ z, |z|≤r → ‖fderiv ℝ F (movingBarrierBottomInput l θ z)‖≤B) →
        (∀ θ z, |z|≤r → ‖sheetSecond F (movingBarrierBottomInput l θ z)‖≤M) →
        (∀ θ z, |z|≤r → let p := movingBarrierBottomInput l θ z
          ‖sheetSecond F p-sheetSecond (referenceRealLift k δ ν ε η 0) p‖≤e) →
        (∀ x θ w, |x|≤1/2 → w∈Icc 0 highTop →
          let p := barrierUnshift (movingBarrierGraph l) (x,θ,w)
          ‖F p-referenceRealLift k δ ν ε η 0 p‖≤e) →
        (∀ x θ w, |x|≤1/2 → w∈Icc 0 highTop →
          let p := barrierUnshift (movingBarrierGraph l) (x,θ,w)
          ‖fderiv ℝ F p-fderiv ℝ (referenceRealLift k δ ν ε η 0) p‖≤e) →
        (∃ q : ℝ, 0<q ∧ ∀ x θ, |x|≤1/2 → q*x^2≤ shiftedFeedbackHeight F (movingBarrierGraph l) x θ 0) ∧
        ∀ x θ w, |x|≤1/2 → w∈Icc 0 highTop →
          shiftedFeedbackHeight F (movingBarrierGraph l) x θ w∈Ico 0 highTop ∧
          (shiftedFeedbackHeight F (movingBarrierGraph l) x θ w=0 ↔ x=0 ∧ w=0) := by
  obtain ⟨r,e₀,hr,hr₁,he₀,h⟩ :=
    literal_reference_small_error_critical_trapping_uniform_angle k δ param hεD hB hM hc hK hD
  exact ⟨r,e₀,hr,hr₁,he₀,h ν⟩

#print axioms referenceRealLift_horizontal_second_height
#print axioms literal_reference_small_error_critical_trapping
#print axioms literal_reference_small_error_critical_trapping_uniform_angle

end
end BasinCrisis
