import NT.MathematicalPhysics.Aklt.CoherentTensor

open Finset Complex MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal Matrix

namespace AKLT.FiniteTensor

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The exact with-density expectation of a product of one-site
functions is given by the corresponding product of matrices. -/
theorem finiteCoherentLaw_moment {z : ℕ} (A : Occupancy V z → ℂ)
    (f : V → Sphere → ℂ) (hf : ∀ v, Continuous (f v)) :
    (∫ n : Directions V, ∏ v, f v (n v) ∂finiteCoherentLaw A) =
      ∑ a : Occupancy V z, ∑ b : Occupancy V z,
        conj (A a)*A b*∏ v, coherentSiteMoment z (f v) (a v) (b v) := by
  rw [finiteCoherentLaw,integral_withDensity_eq_integral_toReal_smul
    (continuous_coherentDensity A).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun n => ∏ v, f v (n v))]
  simp only [ENNReal.toReal_ofReal (coherentDensity_nonneg A _)]
  exact coherentTensor_moment A f hf

inductive SpinTest
  | identity
  | longitudinal
  | raising
  | lowering
  deriving DecidableEq

noncomputable def spinTestFunction : SpinTest → Sphere → ℂ
  | .identity => fun _ => 1
  | .longitudinal => fun n => szCoord n
  | .raising => fun n => 2*transverse n
  | .lowering => fun n => 2*conj (transverse n)

theorem continuous_spinTestFunction (op : SpinTest) :
    Continuous (spinTestFunction op) := by
  cases op
  · exact continuous_const
  · exact Complex.continuous_ofReal.comp continuous_szCoord
  · exact continuous_const.mul continuous_transverse
  · exact continuous_const.mul (Complex.continuous_conj.comp continuous_transverse)

/-- Standard spin matrices in the orthonormal basis indexed by the
number of up slots in a local symmetric spin-half tensor. -/
noncomputable def occupationSpin (z : ℕ) (op : SpinTest) : Matrix (Fin (z+1)) (Fin (z+1)) ℂ :=
  match op with
  | .identity => fun i j => if i=j then 1 else 0
  | .longitudinal => fun i j => if i=j then (i.val:ℂ)-(z:ℂ)/2 else 0
  | .raising => fun i j => if i.val=j.val+1 then
      Complex.ofReal (Real.sqrt (((j.val:ℝ)+1)*((z:ℝ)-j.val))) else 0
  | .lowering => fun i j => if j.val=i.val+1 then
      Complex.ofReal (Real.sqrt (((i.val:ℝ)+1)*((z:ℝ)-i.val))) else 0

noncomputable def spinConversion (z : ℕ) (op : SpinTest) : ℂ :=
  if op=.identity then 1 else ((z:ℂ)/2+1)⁻¹

theorem coherentSiteMoment_spin (z : ℕ) (op : SpinTest) (i j : Fin (z+1)) :
    coherentSiteMoment z (spinTestFunction op) i j =
      spinConversion z op*occupationSpin z op i j := by
  classical
  have h1 : (z:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero z
  have h2 : (z:ℂ)+2 ≠ 0 := by exact_mod_cast (show z+2≠0 by omega)
  have hhalf : (z:ℂ)/2+1 ≠ 0 := by
    rw [show (z:ℂ)/2+1=((z:ℂ)+2)/2 by ring]
    exact div_ne_zero h2 (by norm_num)
  cases op
  · simpa [spinConversion,occupationSpin,spinTestFunction] using coherentSiteMoment_one z i j
  · change ((z:ℂ)+1)*(∫ n : Sphere, coherentSphereEntry z i j n*(szCoord n:ℂ) ∂sphereUniform) = _
    simp_rw [mul_comm (coherentSphereEntry z i j _)]
    rw [coherent_z_symbol]
    simp only [spinConversion,occupationSpin]
    by_cases h : i=j <;> simp [h]
    field_simp
  · change ((z:ℂ)+1)*(∫ n : Sphere, coherentSphereEntry z i j n*(2*transverse n) ∂sphereUniform) = _
    simp_rw [mul_comm (coherentSphereEntry z i j _)]
    rw [coherent_ladder_integral]
    simp only [spinConversion,occupationSpin]
    by_cases h : i.val=j.val+1
    · simp only [h,if_true]
      push_cast
      field_simp
    · simp [h]
  · change ((z:ℂ)+1)*(∫ n : Sphere, coherentSphereEntry z i j n*(2*conj (transverse n)) ∂sphereUniform) = _
    simp_rw [mul_comm (coherentSphereEntry z i j _)]
    rw [coherent_lower_integral]
    simp only [spinConversion,occupationSpin]
    by_cases h : j.val=i.val+1
    · simp only [h,if_true]
      push_cast
      field_simp
    · simp [h]

/-- Any product of distinct-site spin insertions in the finite
coherent law equals the occupation-basis quantum expectation
times exactly one conversion factor per occupied site. -/
theorem finiteCoherentLaw_spin_moment {z : ℕ} (A : Occupancy V z → ℂ)
    (op : V → SpinTest) :
    (∫ n : Directions V, ∏ v, spinTestFunction (op v) (n v) ∂finiteCoherentLaw A) =
      (∏ v, spinConversion z (op v)) *
        ∑ a : Occupancy V z, ∑ b : Occupancy V z,
          conj (A a)*A b*∏ v, occupationSpin z (op v) (a v) (b v) := by
  rw [finiteCoherentLaw_moment A _ (fun v => continuous_spinTestFunction (op v))]
  simp only [coherentSiteMoment_spin,prod_mul_distrib,mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

#print axioms finiteCoherentLaw_moment
#print axioms coherentSiteMoment_spin
#print axioms finiteCoherentLaw_spin_moment

end AKLT.FiniteTensor
