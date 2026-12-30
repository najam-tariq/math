import NT.QuantumInformation.LocalRanks.SpecialUnitaryFisher
import NT.QuantumInformation.LocalRanks.SpecialUnitaryBochner
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Filter Finset Matrix MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ContDiff Topology

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]
local notation "S" => specialUnitaryAlgebra J
local notation "M" => Matrix J J ℂ
local notation "G" => MatSU J
local notation "C" => SUPolynomialCoeffs J
local notation "nuSU" => specialUnitaryHaar J

private theorem diff_of_smooth {f : M → ℝ} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  (contDiff_infty_iff_fderiv.mp hf).1

private theorem suLaplace_smooth (E : ι → S) {f : M → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (suLaplace E f) := by
  unfold suLaplace
  exact ContDiff.sum (fun i _ => suDerive_contDiff (E i) (suDerive_contDiff (E i) hf))

private theorem suEnergy_smooth (E : ι → S) {f g : M → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (suEnergy E f g) := by
  unfold suEnergy
  exact ContDiff.sum (fun i _ => (suDerive_contDiff (E i) hf).mul (suDerive_contDiff (E i) hg))

private theorem suGamma₂_smooth (E : ι → S) {f : M → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (suGamma₂ E f) :=
  ((suLaplace_smooth E (suEnergy_smooth E hf hf)).sub
    (contDiff_const.mul (suEnergy_smooth E hf (suLaplace_smooth E hf)))).div_const _

private theorem suEnergy_symm (E : ι → S) (f g : M → ℝ) (A : M) :
    suEnergy E f g A = suEnergy E g f A := by
  apply sum_congr rfl
  exact fun _ _ => mul_comm _ _

private theorem suEnergy_add_right (E : ι → S) (f : M → ℝ) {g h : M → ℝ}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (A : M) :
    suEnergy E f (fun B => g B + h B) A = suEnergy E f g A + suEnergy E f h A := by
  unfold suEnergy
  simp_rw [suDerive_add_fun _ hg hh, mul_add, sum_add_distrib]

private theorem suEnergy_mul_right (E : ι → S) (f : M → ℝ) {g h : M → ℝ}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (A : M) :
    suEnergy E f (fun B => g B * h B) A = g A * suEnergy E f h A + h A * suEnergy E f g A := by
  unfold suEnergy
  simp_rw [suDerive_mul _ hg hh, mul_add, sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact sum_congr rfl (fun _ _ => by ring)

private theorem suEnergy_exp_left (E : ι → S) {f : M → ℝ} (g : M → ℝ)
    (hf : Differentiable ℝ f) (A : M) :
    suEnergy E (Real.exp ∘ f) g A = Real.exp (f A) * suEnergy E f g A := by
  unfold suEnergy
  simp_rw [suDerive_comp _ hf Real.differentiable_exp, Real.deriv_exp, mul_assoc, Finset.mul_sum]

private theorem suLaplace_exp (E : ι → S) {f : M → ℝ} (hf : ContDiff ℝ ∞ f) :
    suLaplace E (Real.exp ∘ f) = fun A => Real.exp (f A) * (suLaplace E f A + suEnergy E f f A) := by
  funext A
  rw [suLaplace_chain E hf Real.contDiff_exp A]
  simp only [Real.deriv_exp, mul_add]

private def suIntegrate (f : M → ℝ) : ℝ := ∫ U : G, f (specialUnitaryMatrix U) ∂nuSU

private theorem suIntegrable {f : M → ℝ} (hf : Continuous f) :
    Integrable (f ∘ specialUnitaryMatrix) nuSU :=
  (hf.comp specialUnitaryMatrix_continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem sui_add {f g : M → ℝ} (hf : Continuous f) (hg : Continuous g) :
    suIntegrate (fun A => f A + g A) = suIntegrate f + suIntegrate g :=
  integral_add (suIntegrable hf) (suIntegrable hg)

private theorem sui_scale (d : ℝ) (f : M → ℝ) :
    suIntegrate (fun A => d * f A) = d * suIntegrate f := integral_const_mul d _

private theorem sui_green (E : ι → S) {f g : M → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    suIntegrate (fun A => f A * suLaplace E g A) = -suIntegrate (suEnergy E f g) :=
  suLaplace_integral_parts E hg hf

private theorem sui_symm (E : ι → S) {f g : M → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    suIntegrate (fun A => f A * suLaplace E g A) = suIntegrate (fun A => g A * suLaplace E f A) := by
  rw [sui_green E hf hg, sui_green E hg hf]
  congr 1
  congr 1
  funext A
  exact suEnergy_symm E f g A

private theorem suFisherVelocity_exp (E : ι → S) {ψ : M → ℝ} (hψ : ContDiff ℝ ∞ ψ) (A : M) :
    suFisherVelocity E (Real.exp ∘ ψ) (suLaplace E (Real.exp ∘ ψ)) A =
      2 * (Real.exp (ψ A) * suEnergy E ψ (suLaplace E ψ) A) +
      2 * (Real.exp (ψ A) * suEnergy E ψ (suEnergy E ψ ψ) A) +
      suEnergy E ψ ψ A * suLaplace E (Real.exp ∘ ψ) A := by
  let p := Real.exp ∘ ψ
  let B := fun A => suLaplace E ψ A + suEnergy E ψ ψ A
  have hp : Differentiable ℝ p := diff_of_smooth (Real.contDiff_exp.comp hψ)
  have hB : Differentiable ℝ B := diff_of_smooth ((suLaplace_smooth E hψ).add (suEnergy_smooth E hψ hψ))
  have hL : suLaplace E p = fun A => p A * B A := suLaplace_exp E hψ
  have hE (g : M → ℝ) : suEnergy E p g A = p A * suEnergy E ψ g A :=
    suEnergy_exp_left E g (diff_of_smooth hψ) A
  have hE' : suEnergy E ψ p A = p A * suEnergy E ψ ψ A := by
    rw [suEnergy_symm E ψ p A, hE]
  have hn : p A ≠ 0 := (Real.exp_pos _).ne'
  change suFisherVelocity E p (suLaplace E p) A = _
  unfold suFisherVelocity
  rw [hL, hE, suEnergy_mul_right E ψ hp hB, hE', hE]
  have hadd : suEnergy E ψ B A = suEnergy E ψ (suLaplace E ψ) A + suEnergy E ψ (suEnergy E ψ ψ) A :=
    suEnergy_add_right E ψ (diff_of_smooth (suLaplace_smooth E hψ))
      (diff_of_smooth (suEnergy_smooth E hψ hψ)) A
  rw [hadd]
  change _ = 2 * (p A * suEnergy E ψ (suLaplace E ψ) A) +
    2 * (p A * suEnergy E ψ (suEnergy E ψ ψ) A) + suEnergy E ψ ψ A * (p A * B A)
  rw [hE']
  field_simp
  ring

/-- The integrated Fisher variation for a positive exponential equals minus
twice its density-weighted iterated carré du champ. -/
theorem suFisherVelocity_integral_exp (E : ι → S) {ψ : M → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    (∫ U : G, suFisherVelocity E (Real.exp ∘ ψ) (suLaplace E (Real.exp ∘ ψ))
      (specialUnitaryMatrix U) ∂nuSU) =
    -2 * (∫ U : G, Real.exp (ψ (specialUnitaryMatrix U)) * suGamma₂ E ψ (specialUnitaryMatrix U) ∂nuSU) := by
  let p := Real.exp ∘ ψ
  let Q := suEnergy E ψ ψ
  let f (A : M) := p A * suEnergy E ψ (suLaplace E ψ) A
  let g (A : M) := p A * suEnergy E ψ Q A
  let h (A : M) := Q A * suLaplace E p A
  let Z (A : M) := p A * suLaplace E Q A
  have hp : ContDiff ℝ ∞ p := Real.contDiff_exp.comp hψ
  have hQ : ContDiff ℝ ∞ Q := suEnergy_smooth E hψ hψ
  have cf : Continuous f := (hp.mul (suEnergy_smooth E hψ (suLaplace_smooth E hψ))).continuous
  have cg : Continuous g := (hp.mul (suEnergy_smooth E hψ hQ)).continuous
  have ch : Continuous h := (hQ.mul (suLaplace_smooth E hp)).continuous
  have cZ : Continuous Z := (hp.mul (suLaplace_smooth E hQ)).continuous
  have hEq (A : M) : suFisherVelocity E p (suLaplace E p) A = 2 * f A + 2 * g A + h A :=
    suFisherVelocity_exp E hψ A
  have hZ : suIntegrate h = suIntegrate Z := sui_symm E hQ hp
  have hg : suIntegrate g = -suIntegrate Z := by
    have he : g = suEnergy E p Q := funext fun A => (suEnergy_exp_left E Q (diff_of_smooth hψ) A).symm
    rw [he, sui_green E hp hQ, neg_neg]
  change suIntegrate (suFisherVelocity E p (suLaplace E p)) = -2 * suIntegrate (fun A => p A * suGamma₂ E ψ A)
  have hc (A : M) : p A * suGamma₂ E ψ A = (1/2 : ℝ) * Z A + (-1) * f A := by
    simp only [suGamma₂, Q, f, Z]
    ring
  rw [funext hEq, sui_add (f := fun A => 2 * f A + 2 * g A)
    ((continuous_const.mul cf).add (continuous_const.mul cg)) ch,
    sui_add (f := fun A => 2 * f A) (g := fun A => 2 * g A) (continuous_const.mul cf) (continuous_const.mul cg),
    sui_scale 2 f, sui_scale 2 g, hg, hZ, funext hc,
    sui_add (f := fun A => (1/2 : ℝ) * Z A) (g := fun A => (-1) * f A)
      (continuous_const.mul cZ) (continuous_const.mul cf), sui_scale, sui_scale]
  ring

private theorem suDerive_eventuallyEq {f g : M → ℝ} {A : M}
    (h : f =ᶠ[𝓝 A] g) (X : S) : suDerive X f =ᶠ[𝓝 A] suDerive X g :=
  (h.fderiv (𝕜 := ℝ)).mono fun B hB => congrArg (fun F : M →L[ℝ] ℝ => F (suLeftVector X B)) hB

private theorem suLaplace_eventuallyEq (E : ι → S) {f g : M → ℝ} {A : M}
    (h : f =ᶠ[𝓝 A] g) : suLaplace E f =ᶠ[𝓝 A] suLaplace E g := by
  have hh (i : ι) := suDerive_eventuallyEq (suDerive_eventuallyEq h (E i)) (E i)
  filter_upwards [(eventually_all_finset (univ : Finset ι)).2 (fun i _ => hh i)] with B hB
  exact sum_congr rfl hB

private theorem suEnergy_eq_of_eventuallyEq (E : ι → S) {f g p q : M → ℝ} {A : M}
    (h₁ : f =ᶠ[𝓝 A] p) (h₂ : g =ᶠ[𝓝 A] q) : suEnergy E f g A = suEnergy E p q A := by
  apply sum_congr rfl
  intro i _
  rw [(suDerive_eventuallyEq h₁ (E i)).eq_of_nhds, (suDerive_eventuallyEq h₂ (E i)).eq_of_nhds]

private def smoothPositiveClamp (a x : ℝ) : ℝ :=
  a + (x - a) * Real.smoothTransition ((x - a)/a)

private theorem smoothPositiveClamp_smooth (a : ℝ) : ContDiff ℝ ∞ (smoothPositiveClamp a) := by
  have h₁ : ContDiff ℝ ∞ (fun x : ℝ => x - a) := contDiff_id.sub contDiff_const
  have h₂ : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition ((x - a)/a)) :=
    Real.smoothTransition.contDiff.comp (h₁.div_const a)
  exact contDiff_const.add (h₁.mul h₂)

private theorem smoothPositiveClamp_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < smoothPositiveClamp a x := by
  by_cases h : x ≤ a
  · rw [smoothPositiveClamp, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ha.le), mul_zero, add_zero]
    exact ha
  · exact add_pos_of_pos_of_nonneg ha
      (mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (Real.smoothTransition.nonneg _))

private theorem smoothPositiveClamp_eq {a x : ℝ} (ha : 0 < a) (hx : 2*a ≤ x) : smoothPositiveClamp a x = x := by
  have he : 1 ≤ (x-a)/a := (le_div_iff₀ ha).mpr (by linarith)
  rw [smoothPositiveClamp, Real.smoothTransition.one_of_one_le he, mul_one]
  ring

/-- A smooth density positive on the measured subgroup is locally the
exponential of a single smooth ambient function all along the group. -/
theorem suExists_smoothLog {f : M → ℝ} (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ U : G, 0 < f (specialUnitaryMatrix U)) :
    ∃ ψ : M → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ U : G, f =ᶠ[𝓝 (specialUnitaryMatrix U)] Real.exp ∘ ψ := by
  have hc : Continuous (f ∘ specialUnitaryMatrix (J := J)) := hf.continuous.comp specialUnitaryMatrix_continuous
  obtain ⟨W : G, _, hW⟩ := isCompact_univ.exists_isMinOn ⟨1, mem_univ 1⟩ hc.continuousOn
  let a : ℝ := f (specialUnitaryMatrix W) / 3
  have ha : 0 < a := div_pos (hpos W) (by norm_num)
  let ψ := Real.log ∘ (smoothPositiveClamp a ∘ f)
  have hψ : ContDiff ℝ ∞ ψ := ((smoothPositiveClamp_smooth a).comp hf).log
    (fun _ => (smoothPositiveClamp_pos ha _).ne')
  refine ⟨ψ,hψ,?_⟩
  intro U
  have hm : f (specialUnitaryMatrix W) ≤ f (specialUnitaryMatrix U) := hW (mem_univ U)
  have ht : 2*a < f (specialUnitaryMatrix U) := by dsimp [a]; linarith only [hpos W,hm]
  have hnear : ∀ᶠ A in 𝓝 (specialUnitaryMatrix U), 2*a < f A :=
    hf.continuous.continuousAt.eventually (Ioi_mem_nhds ht)
  filter_upwards [hnear] with A hA
  change f A = Real.exp (Real.log (smoothPositiveClamp a (f A)))
  rw [Real.exp_log (smoothPositiveClamp_pos ha _), smoothPositiveClamp_eq ha hA.le]

/-- For a smooth positive density, Fisher information dissipates at least
at the rate supplied by the checked curvature coefficient. All integrals
are over the original normalized special-unitary Haar measure. -/
theorem suFisherVelocity_integral_le (b : Module.Basis ι ℝ S) (hb : SUFrameIsOrthonormal b)
    {f : M → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ U : G, 0 < f (specialUnitaryMatrix U)) :
    (∫ U : G, suFisherVelocity b f (suLaplace b f) (specialUnitaryMatrix U) ∂nuSU) ≤
      -(Fintype.card J : ℝ) * suFisher b f := by
  obtain ⟨ψ,hψ,hnear⟩ := suExists_smoothLog hf hpos
  let p := Real.exp ∘ ψ
  let Q := suEnergy b ψ ψ
  let L := suGamma₂ b ψ
  have hp : ContDiff ℝ ∞ p := Real.contDiff_exp.comp hψ
  have hQ : ContDiff ℝ ∞ Q := suEnergy_smooth b hψ hψ
  have hL : ContDiff ℝ ∞ L := suGamma₂_smooth b hψ
  have hEq (U : G) : suFisherVelocity b f (suLaplace b f) (specialUnitaryMatrix U) =
      suFisherVelocity b p (suLaplace b p) (specialUnitaryMatrix U) := by
    have he := hnear U
    have hv := suLaplace_eventuallyEq b he
    unfold suFisherVelocity
    rw [suEnergy_eq_of_eventuallyEq b he hv, suEnergy_eq_of_eventuallyEq b he he,
      he.eq_of_nhds, hv.eq_of_nhds]
  have hI : suFisher b f = suIntegrate (fun A => p A * Q A) := by
    apply integral_congr_ae
    filter_upwards [] with U
    let A := specialUnitaryMatrix U
    have he := hnear U
    change suEnergy b f f A / f A = p A * Q A
    rw [suEnergy_eq_of_eventuallyEq b he he, he.eq_of_nhds]
    change suEnergy b p p A / p A = p A * Q A
    have hex (g : M → ℝ) : suEnergy b p g A = p A * suEnergy b ψ g A :=
      suEnergy_exp_left b g (diff_of_smooth hψ) A
    rw [hex p, suEnergy_symm b ψ p A, hex ψ]
    field_simp [show p A ≠ 0 from (Real.exp_pos _).ne']
    rfl
  have hM : ((Fintype.card J : ℝ)/2) * suIntegrate (fun A => p A * Q A) ≤
      suIntegrate (fun A => p A * L A) := by
    rw [← sui_scale]
    apply integral_mono (suIntegrable (f := fun A => ((Fintype.card J : ℝ)/2) * (p A * Q A))
      (continuous_const.mul (hp.continuous.mul hQ.continuous)))
      (suIntegrable (f := fun A => p A * L A) (hp.continuous.mul hL.continuous))
    intro U
    have ha : 0 ≤ p (specialUnitaryMatrix U) := (Real.exp_pos _).le
    have he := mul_le_mul_of_nonneg_left (suGamma₂_ge_ricci b hb hψ (specialUnitaryMatrix U)) ha
    change ((Fintype.card J : ℝ)/2) * (p (specialUnitaryMatrix U) * Q (specialUnitaryMatrix U)) ≤
      p (specialUnitaryMatrix U) * L (specialUnitaryMatrix U)
    calc
      _ = p (specialUnitaryMatrix U) * (((Fintype.card J : ℝ)/2) * Q (specialUnitaryMatrix U)) := by ring
      _ ≤ _ := he
  simp_rw [hEq]
  rw [show (∫ U : G, suFisherVelocity b p (suLaplace b p) (specialUnitaryMatrix U) ∂nuSU) =
      -2 * suIntegrate (fun A => p A * L A) from suFisherVelocity_integral_exp b hψ, hI]
  linarith only [hM]

#print axioms suFisherVelocity_integral_exp
#print axioms suExists_smoothLog
#print axioms suFisherVelocity_integral_le

end
end SeparableVolume
