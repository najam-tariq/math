import NT.QuantumInformation.LocalRanks.SpecialUnitaryMaximum

open Finset Filter Matrix MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ContDiff Topology

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]
local notation "S" => specialUnitaryAlgebra J
local notation "M" => Matrix J J ℂ
local notation "G" => MatSU J
local notation "C" => SUPolynomialCoeffs J
local notation "nuSU" => specialUnitaryHaar J
local notation "slab" => fun a b : ℝ => Set.prod (Set.Icc a b) (Set.univ : Set G)

/-- Fisher information of an ambient test restricted to the original Haar law. -/
def suFisher (E : ι → S) (f : M → ℝ) : ℝ :=
  ∫ U : G, suEnergy E f f (specialUnitaryMatrix U) / f (specialUnitaryMatrix U) ∂nuSU

/-- Pointwise variation of the Fisher integrand along a velocity `g`. -/
def suFisherVelocity (E : ι → S) (f g : M → ℝ) (A : M) : ℝ :=
  2 * suEnergy E f g A / f A - suEnergy E f f A * g A / (f A)^2

private theorem hasDerivAt_quotient_variation {N f : ℝ → ℝ} {n' f' t : ℝ}
    (hN : HasDerivAt N n' t) (hf : HasDerivAt f f' t) (hne : f t ≠ 0) :
    HasDerivAt (fun s => N s / f s) (n' / f t - N t * f' / (f t)^2) t := by
  convert hN.div hf hne using 1
  field_simp

attribute [local irreducible] suPolynomialHeat

set_option maxHeartbeats 600000 in
/-- Exact time derivative of the Fisher information along the constructed
polynomial heat solution, whenever the initial data are positive on the group.
This is the rational variation formula, before the integrated Bochner step. -/
theorem suPolynomialHeat_fisher_hasDerivAt (E : ι → S) {n : ℕ} (c : C n) {t : ℝ} (ht : 0 ≤ t)
    (hinit : ∀ U : G, 0 < suPolynomialEval (J := J) (n := n) c (specialUnitaryMatrix (J := J) U)) :
    HasDerivAt (fun s => suFisher (J := J) (ι := ι) E (suPolynomialHeat (J := J) (ι := ι) (n := n) E c s))
      (∫ U : G, suFisherVelocity (J := J) (ι := ι) E
        (suPolynomialHeat (J := J) (ι := ι) (n := n) E c t)
        (suLaplace E (suPolynomialHeat (J := J) (ι := ι) (n := n) E c t))
        (specialUnitaryMatrix (J := J) U) ∂nuSU) t := by
  let u := suPolynomialHeat (J := J) (ι := ι) (n := n) E c
  let v (s : ℝ) := suLaplace (J := J) (ι := ι) E (u s)
  let emb : ℝ × G → ℝ × M := fun p => (p.1,specialUnitaryMatrix (J := J) p.2)
  let r (s : ℝ) (U : G) := u s (specialUnitaryMatrix (J := J) U)
  let w (s : ℝ) (U : G) := v s (specialUnitaryMatrix (J := J) U)
  let a (i : ι) (s : ℝ) (U : G) := suDerive (E i) (u s) (specialUnitaryMatrix (J := J) U)
  let b (i : ι) (s : ℝ) (U : G) := suDerive (E i) (v s) (specialUnitaryMatrix (J := J) U)
  have hemb : Continuous emb := continuous_fst.prodMk
    ((specialUnitaryMatrix_continuous (J := J)).comp continuous_snd)
  have hr : Continuous (Function.uncurry r) :=
    (suPolynomialHeat_continuous_joint (J := J) (ι := ι) (n := n) E c).comp hemb
  have hw : Continuous (Function.uncurry w) :=
    (suPolynomialHeat_generator_continuous_joint (J := J) (ι := ι) (n := n) E c).comp hemb
  have ha (i : ι) : Continuous (Function.uncurry (a i)) :=
    (suPolynomialHeat_derive_continuous_joint (J := J) (ι := ι) (n := n) E c (E i)).comp hemb
  have hb (i : ι) : Continuous (Function.uncurry (b i)) :=
    (suPolynomialHeat_generator_derive_continuous_joint (J := J) (ι := ι) (n := n) E c (E i)).comp hemb
  obtain ⟨m,hm,hL⟩ := suPolynomialHeat_pos (J := J) (ι := ι) (n := n) E c hinit
  obtain ⟨δ,hδ,hp⟩ := suExists_positive_slab (J := J) (u := r) hr (fun U => hm.trans_le (hL t ht U))
  let N (s : ℝ) (U : G) := ∑ i, a i s U * a i s U
  let K (s : ℝ) (U : G) := ∑ i, a i s U * b i s U
  let A (s : ℝ) (U : G) := N s U / r s U
  let B (s : ℝ) (U : G) := 2 * K s U / r s U - N s U * w s U / (r s U)^2
  have hN : Continuous (Function.uncurry N) := continuous_finset_sum _ (fun i _ => (ha i).mul (ha i))
  have hK : Continuous (Function.uncurry K) := continuous_finset_sum _ (fun i _ => (ha i).mul (hb i))
  have hnz (p : ℝ × G) (hp' : p ∈ slab (t-δ) (t+δ)) : r p.1 p.2 ≠ 0 := (hp p.1 hp'.1 p.2).ne'
  have hA : ContinuousOn (Function.uncurry A) (slab (t-δ) (t+δ)) := hN.continuousOn.div hr.continuousOn hnz
  have hB : ContinuousOn (Function.uncurry B) (slab (t-δ) (t+δ)) :=
    (((continuous_const.mul hK).continuousOn).div hr.continuousOn hnz).sub
      ((hN.mul hw).continuousOn.div (hr.pow 2).continuousOn (fun p hp' => pow_ne_zero 2 (hnz p hp')))
  have hpoint (s : ℝ) (hs : s ∈ Icc (t-δ) (t+δ)) (U : G) :
      HasDerivAt (fun z => A z U) (B s U) s := by
    have hq (i : ι) : HasDerivAt (fun z => a i z U) (b i s U) s :=
      suPolynomialHeat_derive_hasDerivAt (J := J) (ι := ι) (n := n) E c (E i) s
        (specialUnitaryMatrix (J := J) U)
    have hsum := HasDerivAt.fun_sum (fun i (_ : i ∈ (univ : Finset ι)) => (hq i).mul (hq i))
    have hk : HasDerivAt (fun z => N z U) (2 * K s U) s := by
      convert hsum using 1
      change 2 * (∑ i, a i s U * b i s U) = ∑ i, (b i s U * a i s U + a i s U * b i s U)
      rw [Finset.mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    have hden : HasDerivAt (fun z => r z U) (w s U) s :=
      suPolynomialHeat_hasDerivAt (J := J) (ι := ι) (n := n) E c s (specialUnitaryMatrix (J := J) U)
    exact hasDerivAt_quotient_variation hk hden (hp s hs U).ne'
  exact suIntegral_hasDerivAt_slab (J := J) (A := A) (B := B)
    (a := t-δ) (b := t+δ) (by linarith) (by linarith) hA hB hpoint

#print axioms suPolynomialHeat_fisher_hasDerivAt

end
end SeparableVolume
