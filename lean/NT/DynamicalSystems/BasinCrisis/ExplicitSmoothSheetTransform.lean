import NT.DynamicalSystems.BasinCrisis.SheetSmoothLimit
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace BasinCrisis

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subtract the exact linear horizontal expansion first. The
fixed equation is still that of the actual coupled map, but this
iteration evaluates the next right hand side on the old graph. -/
def explicitSheetStep (Λ : ℝ) (P : E×ℝ→ℝ) (Y : E×ℝ→E) (g : E→ℝ) (z : E) : ℝ :=
  Λ⁻¹*(g (Y (z,g z))-P (z,g z))

theorem explicitSheetStep_fixed_iff {Λ : ℝ} (hΛ : 0 < Λ)
    (P : E×ℝ→ℝ) (Y : E×ℝ→E) (g : E→ℝ) :
    explicitSheetStep Λ P Y g=g ↔ ∀ z, Λ*g z+P (z,g z)=g (Y (z,g z)) := by
  constructor
  · intro h z
    have he := congrFun h z
    unfold explicitSheetStep at he
    field_simp at he
    linarith
  · intro h
    funext z
    have hz := h z
    unfold explicitSheetStep
    field_simp
    linarith

private theorem sheet_id_jet_norm {j : ℕ} (hj : 1 ≤ j) (z : E) :
    ‖iteratedFDeriv ℝ j (id:E→E) z‖ ≤ 1 := by
  cases j with
  | zero => omega
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv]
    have hd : fderiv ℝ (id:E→E) = fun _ => ContinuousLinearMap.id ℝ E := by
      funext x
      exact fderiv_id
    rw [hd]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ n =>
      simpa only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n),Pi.zero_apply,norm_zero] using (zero_le_one : (0:ℝ) ≤ 1)

private theorem sheet_positive_jet_sub_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Y : E→F) (hY : ContDiff ℝ 4 Y) (c : F) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 4) (z : E) :
    iteratedFDeriv ℝ j (fun v => Y v-c) z = iteratedFDeriv ℝ j Y z := by
  change iteratedFDeriv ℝ j (Y-(fun _ => c)) z = _
  rw [iteratedFDeriv_sub_apply (hY.of_le (by exact_mod_cast hj')).contDiffAt contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega),Pi.zero_apply,sub_zero]

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 220000 in
set_option maxRecDepth 4400 in
/-- A large linear expansion absorbs a uniform four-jet bound for
the smooth graph iterates. The center lift need not be bounded in
value: its zeroth jet is removed before bounding its positive jets. -/
theorem explicitSheetStep_four_jet_envelope
    {Λ w B C : ℝ} (hΛ : 0 < Λ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hDom : 24*w*(24*B)^4+24*C ≤ Λ*w)
    (P : E×ℝ→ℝ) (Y : E×ℝ→E) (g : E→ℝ)
    (hP : ContDiff ℝ 4 P) (hY : ContDiff ℝ 4 Y) (hg : ContDiff ℝ 4 g)
    (hPa : ∀ p : E×ℝ, |p.2| ≤ w → ∀ j : ℕ, j ≤ 4 → ‖iteratedFDeriv ℝ j P p‖ ≤ C)
    (hYa : ∀ p : E×ℝ, |p.2| ≤ w → ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j Y p‖ ≤ B)
    (hga : ∀ z (j : ℕ), j ≤ 4 → ‖iteratedFDeriv ℝ j g z‖ ≤ w) :
    ContDiff ℝ 4 (explicitSheetStep Λ P Y g) ∧
      ∀ z (j : ℕ), j ≤ 4 → ‖iteratedFDeriv ℝ j (explicitSheetStep Λ P Y g) z‖ ≤ w := by
  let I := fun z : E => (z,g z)
  let G := g∘(Y∘I)
  let H := P∘I
  have hI : ContDiff ℝ 4 I := contDiff_id.prodMk hg
  have hG : ContDiff ℝ 4 G := hg.comp (hY.comp hI)
  have hH : ContDiff ℝ 4 H := hP.comp hI
  have hF : ContDiff ℝ 4 (fun z => G z-H z) := hG.sub hH
  have hS : explicitSheetStep Λ P Y g = fun z => Λ⁻¹ • (G z-H z) := rfl
  refine ⟨?_,?_⟩
  · rw [hS]; exact hF.const_smul _
  intro z j hj
  have hPz : |(I z).2| ≤ w := by
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hga z 0 (by decide)
  have hIjet (i : ℕ) (hi₁ : 1 ≤ i) (hi : i ≤ 4) : ‖iteratedFDeriv ℝ i I z‖ ≤ (1:ℝ)^i := by
    change ‖iteratedFDeriv ℝ i (fun z => (id z,g z)) z‖ ≤ _
    rw [iteratedFDeriv_prodMk (contDiffAt_id) hg.contDiffAt (by exact_mod_cast hi),
      ContinuousMultilinearMap.opNorm_prod,one_pow]
    exact max_le (sheet_id_jet_norm hi₁ z) ((hga z i hi).trans hw₁)
  have hFAC (i : ℕ) (hi : i ≤ 4) : (i.factorial:ℝ) ≤ 24 := by
    exact_mod_cast (Nat.factorial_le hi : i.factorial ≤ 24)
  have hB₀ : 0 ≤ B := by linarith
  have hYI (i : ℕ) (hi₁ : 1 ≤ i) (hi : i ≤ 4) : ‖iteratedFDeriv ℝ i (Y∘I) z‖ ≤ (24*B)^i := by
    let Y₀ := fun p : E×ℝ => Y p-Y (I z)
    have hY₀ : ContDiff ℝ 4 Y₀ := hY.sub contDiff_const
    have hZ : ∀ j, j ≤ i → ‖iteratedFDeriv ℝ j Y₀ (I z)‖ ≤ B := by
      intro j hj'
      by_cases hz : j = 0
      · subst j
        rw [norm_iteratedFDeriv_zero]
        simpa [Y₀] using hB₀
      · rw [sheet_positive_jet_sub_const Y hY (Y (I z)) j (by omega) (hj'.trans hi) (I z)]
        exact hYa (I z) hPz j (by omega) (hj'.trans hi)
    have hz := norm_iteratedFDeriv_comp_le hY₀ hI (show (i:WithTop ℕ∞) ≤ 4 by exact_mod_cast hi) z hZ
      (fun j hj₁ hj' => hIjet j hj₁ (hj'.trans hi))
    change ‖iteratedFDeriv ℝ i (fun a => (Y∘I) a-Y (I z)) z‖ ≤ _ at hz
    rw [sheet_positive_jet_sub_const (Y∘I) (hY.comp hI) (Y (I z)) i hi₁ hi z,one_pow,mul_one] at hz
    exact (hz.trans (mul_le_mul_of_nonneg_right (hFAC i hi) hB₀)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ 24*B by linarith) hi₁)
  have hP' := norm_iteratedFDeriv_comp_le hP hI (show (j:WithTop ℕ∞) ≤ 4 by exact_mod_cast hj) z
    (fun i hi => hPa (I z) hPz i (hi.trans hj)) (fun i hi₁ hi => hIjet i hi₁ (hi.trans hj))
  have hG' := norm_iteratedFDeriv_comp_le hg (hY.comp hI) (show (j:WithTop ℕ∞) ≤ 4 by exact_mod_cast hj) z
    (fun i hi => hga ((Y∘I) z) i (hi.trans hj)) (fun i hi₁ hi => hYI i hi₁ (hi.trans hj))
  rw [hS,iteratedFDeriv_const_smul_apply' (hF.of_le (by exact_mod_cast hj)).contDiffAt,
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hΛ.le)]
  change Λ⁻¹*‖iteratedFDeriv ℝ j (G-H) z‖ ≤ w
  rw [iteratedFDeriv_sub (hG.of_le (by exact_mod_cast hj)) (hH.of_le (by exact_mod_cast hj))]
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ hΛ).2
  have hPcap : ‖iteratedFDeriv ℝ j H z‖ ≤ 24*C := by
    exact (hP'.trans_eq (by rw [one_pow,mul_one])).trans (mul_le_mul_of_nonneg_right (hFAC j hj) hC)
  have hGcap : ‖iteratedFDeriv ℝ j G z‖ ≤ 24*w*(24*B)^4 :=
    hG'.trans (mul_le_mul (mul_le_mul_of_nonneg_right (hFAC j hj) hw₀)
      (pow_le_pow_right₀ (by linarith : 1 ≤ 24*B) hj) (by positivity) (by positivity))
  exact ((norm_sub_le _ _).trans (add_le_add hGcap hPcap)).trans (hDom.trans_eq (mul_comm _ _))

#print axioms explicitSheetStep_fixed_iff
#print axioms explicitSheetStep_four_jet_envelope

end
end BasinCrisis
