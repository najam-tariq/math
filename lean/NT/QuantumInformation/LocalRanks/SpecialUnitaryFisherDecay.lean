import NT.QuantumInformation.LocalRanks.SpecialUnitaryFisherDissipation

open Filter Matrix MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator ContDiff Topology

namespace SeparableVolume
noncomputable section

private theorem exp_mul_hasDerivAt (a t : ℝ) : HasDerivAt (fun s => Real.exp (a*s)) (a * Real.exp (a*t)) t := by
  have h : HasDerivAt (fun s : ℝ => a*s) a t := by
    simpa only [mul_one] using (hasDerivAt_id t).const_mul a
  simpa only [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (a*t)).comp t h

private theorem decay_of_hasDerivAt_le (a : ℝ) {I : ℝ → ℝ}
    (h : ∀ s, 0 ≤ s → ∃ d, HasDerivAt I d s ∧ d ≤ -a * I s) {t : ℝ} (ht : 0 ≤ t) :
    I t ≤ Real.exp (-a*t) * I 0 := by
  let F := fun s => Real.exp (a*s) * I s
  have hd (s : ℝ) (hs : 0 ≤ s) : ∃ d, HasDerivAt F d s ∧ d ≤ 0 := by
    obtain ⟨d,hd,hd'⟩ := h s hs
    refine ⟨a * Real.exp (a*s) * I s + Real.exp (a*s) * d,(exp_mul_hasDerivAt a s).mul hd,?_⟩
    have he := mul_le_mul_of_nonneg_left hd' (Real.exp_pos (a*s)).le
    nlinarith only [he]
  have hanti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · intro s hs
      obtain ⟨d,hd,_⟩ := hd s hs
      exact hd.continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      obtain ⟨d,hd,_⟩ := hd s (le_of_lt hs)
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      obtain ⟨d,hd,hd'⟩ := hd s (le_of_lt hs)
      rwa [hd.deriv]
  have h0 := hanti (show (0 : ℝ) ∈ Ici (0 : ℝ) from mem_Ici.mpr le_rfl) ht ht
  have ht' : Real.exp (a*t) * I t ≤ I 0 := by simpa [F] using h0
  calc
    I t = Real.exp (-a*t) * (Real.exp (a*t) * I t) := by
      rw [←mul_assoc, ←Real.exp_add, show -a*t + a*t = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left ht' (Real.exp_pos _).le

private theorem entropy_drop_of_expBound (a : ℝ) (ha : 0 < a) {H I : ℝ → ℝ}
    (hd : ∀ s, 0 ≤ s → HasDerivAt H (-I s) s)
    (hi : ∀ s, 0 ≤ s → I s ≤ Real.exp (-a*s) * I 0) {t : ℝ} (ht : 0 ≤ t) :
    H 0 - H t ≤ (I 0 / a) * (1 - Real.exp (-a*t)) := by
  let F := fun s => H s - (I 0 / a) * Real.exp (-a*s)
  have hdF (s : ℝ) (hs : 0 ≤ s) : HasDerivAt F (-I s + I 0 * Real.exp (-a*s)) s := by
    have he := (hd s hs).sub ((exp_mul_hasDerivAt (-a) s).const_mul (I 0/a))
    convert he using 1
    field_simp [ha.ne']
    ring
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun s hs => (hdF s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact (hdF s (le_of_lt hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hdF s (le_of_lt hs)).deriv]
      linarith only [hi s (le_of_lt hs)]
  have he := hm (show (0 : ℝ) ∈ Ici (0 : ℝ) from mem_Ici.mpr le_rfl) ht ht
  simp only [F,mul_zero,Real.exp_zero,mul_one] at he
  rw [mul_sub, mul_one]
  linarith only [he]

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]
local notation "S" => specialUnitaryAlgebra J
local notation "G" => MatSU J
local notation "M" => Matrix J J ℂ
local notation "C" => SUPolynomialCoeffs J
local notation "nuSU" => specialUnitaryHaar J

attribute [local irreducible] suPolynomialHeat

set_option maxHeartbeats 700000 in
/-- Fisher information of the actual heat evolution decays at rate `card J`
in the bi-invariant Hilbert–Schmidt metric. -/
theorem suPolynomialHeat_fisher_decay (b : Module.Basis ι ℝ S) (hb : SUFrameIsOrthonormal b)
    {n : ℕ} (c : C n) {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ U : G, 0 < suPolynomialEval (J := J) (n := n) c (specialUnitaryMatrix (J := J) U)) :
    suFisher (J := J) (ι := ι) b (suPolynomialHeat (J := J) (ι := ι) (n := n) b c t) ≤
      Real.exp (-(Fintype.card J : ℝ)*t) * suFisher (J := J) (ι := ι) b (suPolynomialEval (J := J) (n := n) c) := by
  have h (s : ℝ) (hs : 0 ≤ s) :
      ∃ d, HasDerivAt (fun r => suFisher (J := J) (ι := ι) b
        (suPolynomialHeat (J := J) (ι := ι) (n := n) b c r)) d s ∧
        d ≤ -(Fintype.card J : ℝ) * suFisher (J := J) (ι := ι) b
          (suPolynomialHeat (J := J) (ι := ι) (n := n) b c s) := by
    refine ⟨_,suPolynomialHeat_fisher_hasDerivAt (J := J) (ι := ι) (n := n) b c hs hp,?_⟩
    obtain ⟨m,hm,hm'⟩ := suPolynomialHeat_pos (J := J) (ι := ι) (n := n) b c hp
    exact suFisherVelocity_integral_le (J := J) (ι := ι) b hb
      (suPolynomialHeat_contDiff (J := J) (ι := ι) (n := n) b c s) (fun U => hm.trans_le (hm' s hs U))
  simpa only [suPolynomialHeat_zero] using decay_of_hasDerivAt_le (Fintype.card J : ℝ) h ht

set_option maxHeartbeats 800000 in
/-- The finite-time entropy drop of the polynomial solution is bounded by its
initial Fisher information and the exact exponential curvature rate. -/
theorem suPolynomialHeat_entropy_drop_le [Nonempty J] (b : Module.Basis ι ℝ S) (hb : SUFrameIsOrthonormal b)
    {n : ℕ} (c : C n) {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ U : G, 0 < suPolynomialEval (J := J) (n := n) c (specialUnitaryMatrix (J := J) U)) :
    testEntropy nuSU (suPolynomialEval (J := J) (n := n) c ∘ specialUnitaryMatrix (J := J)) -
      testEntropy nuSU (suPolynomialHeat (J := J) (ι := ι) (n := n) b c t ∘ specialUnitaryMatrix (J := J)) ≤
      (suFisher (J := J) (ι := ι) b (suPolynomialEval (J := J) (n := n) c) / (Fintype.card J : ℝ)) *
        (1 - Real.exp (-(Fintype.card J : ℝ)*t)) := by
  let H (s : ℝ) := testEntropy nuSU (suPolynomialHeat (J := J) (ι := ι) (n := n) b c s ∘ specialUnitaryMatrix (J := J))
  let I (s : ℝ) := suFisher (J := J) (ι := ι) b (suPolynomialHeat (J := J) (ι := ι) (n := n) b c s)
  have ha : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hD (s : ℝ) (hs : 0 ≤ s) : HasDerivAt H (-I s) s :=
    suPolynomialHeat_entropy_forward (J := J) (ι := ι) (n := n) b c hs hp
  have hI (s : ℝ) (hs : 0 ≤ s) : I s ≤ Real.exp (-(Fintype.card J : ℝ)*s) * I 0 := by
    simpa only [I, suPolynomialHeat_zero] using suPolynomialHeat_fisher_decay (J := J) (ι := ι) (n := n) b hb c hs hp
  have he := entropy_drop_of_expBound (Fintype.card J : ℝ) ha hD hI ht
  simpa only [H,I,suPolynomialHeat_zero] using he

#print axioms suPolynomialHeat_fisher_decay
#print axioms suPolynomialHeat_entropy_drop_le

end
end SeparableVolume
