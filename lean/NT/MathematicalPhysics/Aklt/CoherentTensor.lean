import NT.MathematicalPhysics.Aklt.OccupationBasis
import Mathlib.MeasureTheory.Integral.Pi

open Finset Complex MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal

namespace AKLT.FiniteTensor

open ManySite

variable {V : Type*} [Fintype V] [LinearOrder V]

abbrev Directions (V : Type*) := V → Sphere

noncomputable def sphereProduct (V : Type*) [Fintype V] : Measure (Directions V) :=
  Measure.pi (fun _ : V => sphereUniform)

instance sphereProduct_probability : IsProbabilityMeasure (sphereProduct V) := by
  unfold sphereProduct
  infer_instance

noncomputable def coherentQuadratic {z : ℕ} (A : Occupancy V z → ℂ) (n : Directions V) : ℂ :=
  ∑ a : Occupancy V z, ∑ b : Occupancy V z, conj (A a)*A b*
    ∏ v, coherentSphereEntry z (a v) (b v) (n v)

noncomputable def coherentScalar (V : Type*) [Fintype V] (z : ℕ) : ℝ :=
  ((z:ℝ)+1)^(Fintype.card V)

noncomputable def coherentDensity {z : ℕ} (A : Occupancy V z → ℂ) (n : Directions V) : ℝ :=
  coherentScalar V z*(coherentQuadratic A n).re

/-- The intrinsic tensor coherent matrix contraction is the squared
ordinary overlap at the actual normalized lift. -/
theorem coherentQuadratic_eq_overlap {z : ℕ} (A : Occupancy V z → ℂ) (n : Directions V) :
    coherentQuadratic A n = Complex.ofReal (normSq
      (∑ a : Occupancy V z, A a*∏ v, conj (coherentAmplitude z (sphereSpinor (n v)) (a v)))) := by
  have he (a b : Occupancy V z) (v : V) :
      coherentSphereEntry z (a v) (b v) (n v) =
        coherentAmplitude z (sphereSpinor (n v)) (a v)*
          conj (coherentAmplitude z (sphereSpinor (n v)) (b v)) :=
    coherentSphereEntry_eq_amplitude _ _ _ _ _ (sphereSpinor_mass _) (sphereSpinor_bloch _)
  rw [normSq_eq_conj_mul_self]
  simp only [coherentQuadratic,map_sum,map_mul,map_prod,conj_conj,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  simp_rw [he,Finset.prod_mul_distrib]
  ac_rfl

theorem coherentDensity_nonneg {z : ℕ} (A : Occupancy V z → ℂ) (n : Directions V) :
    0≤coherentDensity A n := by
  rw [coherentDensity,coherentQuadratic_eq_overlap,ofReal_re]
  exact mul_nonneg (by unfold coherentScalar; positivity) (normSq_nonneg _)

theorem coherentDensity_ofReal {z : ℕ} (A : Occupancy V z → ℂ) (n : Directions V) :
    Complex.ofReal (coherentDensity A n) =
      (coherentScalar V z:ℂ)*coherentQuadratic A n := by
  rw [coherentDensity,coherentQuadratic_eq_overlap,ofReal_re,ofReal_mul]

/-- Physical identity on the full symmetric tensor, not an
independent classical model or a single-site sandwich. -/
theorem coherentDensity_physical {z : ℕ} (ψ : State V z) (hψ : LocalSymmetry ψ)
    (n : Directions V) :
    coherentDensity (occupationCoeff ψ) n =
      coherentScalar V z*normSq
        (spinorEval (fun v => braArgument (sphereSpinor (n v))) (tensorForm z ψ)) := by
  rw [coherentDensity,coherentQuadratic_eq_overlap,ofReal_re,
    tensorForm_coherent_overlap ψ hψ]

theorem continuous_coherentSphereEntry (z : ℕ) (i j : Fin (z+1)) :
    Continuous (coherentSphereEntry z i j) := by
  let C := (coherentScale z i:ℂ)*(coherentScale z j:ℂ)
  have hf (a b : ℕ) : Continuous (fun n : Sphere =>
      Complex.ofReal (height01 n^a*(1-height01 n)^b)) :=
    continuous_ofReal.comp ((continuous_height01.pow a).mul
      ((continuous_const.sub continuous_height01).pow b))
  by_cases h : i.val≤j.val
  · have ht : Continuous (fun n : Sphere => C*
        (Complex.ofReal (height01 n^i.val*(1-height01 n)^(z-j.val))*transverse n^(j.val-i.val))) :=
      continuous_const.mul ((hf i.val (z-j.val)).mul (continuous_transverse.pow (j.val-i.val)))
    convert ht using 1
    funext n
    simp only [coherentSphereEntry,if_pos h,C]
  · have ht : Continuous (fun n : Sphere => C*
        (Complex.ofReal (height01 n^j.val*(1-height01 n)^(z-i.val))*(conj (transverse n))^(i.val-j.val))) :=
      continuous_const.mul ((hf j.val (z-i.val)).mul
        ((Complex.continuous_conj.comp continuous_transverse).pow (i.val-j.val)))
    convert ht using 1
    funext n
    simp only [coherentSphereEntry,if_neg h,C]

theorem continuous_coherentQuadratic {z : ℕ} (A : Occupancy V z → ℂ) :
    Continuous (coherentQuadratic A) := by
  unfold coherentQuadratic
  apply continuous_finset_sum
  intro a _
  apply continuous_finset_sum
  intro b _
  apply continuous_const.mul
  exact continuous_finset_prod _ (fun v _ =>
    (continuous_coherentSphereEntry z (a v) (b v)).comp (continuous_apply v))

theorem continuous_coherentDensity {z : ℕ} (A : Occupancy V z → ℂ) :
    Continuous (coherentDensity A) :=
  continuous_const.mul (Complex.continuous_re.comp (continuous_coherentQuadratic A))

theorem sphereProduct_integrable_continuous {E : Type*} [NormedAddCommGroup E]
    {f : Directions V → E} (hf : Continuous f) : Integrable f (sphereProduct V) := by
  letI : CompactSpace Sphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0:E3) 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

noncomputable def coherentSiteMoment (z : ℕ) (f : Sphere → ℂ) (i j : Fin (z+1)) : ℂ :=
  ((z:ℂ)+1)*(∫ n : Sphere, coherentSphereEntry z i j n*f n ∂sphereUniform)

/-- The finite tensor moment formula. Inserting a local function at
each site gives the tensor product of its integrated single-site
matrices. The coefficients use the physical bra convention. -/
theorem coherentTensor_moment {z : ℕ} (A : Occupancy V z → ℂ)
    (f : V → Sphere → ℂ) (hf : ∀ v, Continuous (f v)) :
    (∫ n : Directions V, Complex.ofReal (coherentDensity A n)*∏ v, f v (n v) ∂sphereProduct V) =
      ∑ a : Occupancy V z, ∑ b : Occupancy V z,
        conj (A a)*A b*∏ v, coherentSiteMoment z (f v) (a v) (b v) := by
  classical
  let K (a b : Occupancy V z) (v : V) (n : Sphere) :=
    coherentSphereEntry z (a v) (b v) n*f v n
  let G (a b : Occupancy V z) (n : Directions V) :=
    (coherentScalar V z:ℂ)*(conj (A a)*A b)*∏ v, K a b v (n v)
  have hG (a b : Occupancy V z) : Continuous (G a b) := by
    apply continuous_const.mul
    apply continuous_finset_prod
    intro v _
    exact ((continuous_coherentSphereEntry z (a v) (b v)).mul (hf v)).comp
      (continuous_apply v)
  have he (n : Directions V) :
      Complex.ofReal (coherentDensity A n)*(∏ v, f v (n v)) = ∑ a, ∑ b, G a b n := by
    rw [coherentDensity_ofReal]
    simp only [coherentQuadratic,mul_sum,sum_mul]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    dsimp only [G,K]
    rw [prod_mul_distrib]
    ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun a _ =>
    sphereProduct_integrable_continuous (continuous_finset_sum _ (fun b _ => hG a b)))]
  apply sum_congr rfl
  intro a _
  rw [integral_finset_sum _ (fun b _ => sphereProduct_integrable_continuous (hG a b))]
  apply sum_congr rfl
  intro b _
  calc
    _ = (coherentScalar V z:ℂ)*(conj (A a)*A b)*
        ∫ n : Directions V, (∏ v, K a b v (n v)) ∂sphereProduct V := integral_const_mul _ _
    _ = (coherentScalar V z:ℂ)*(conj (A a)*A b)*
        ∏ v, ∫ n : Sphere, K a b v n ∂sphereUniform := by
      congr 1
      exact integral_fintype_prod_eq_prod (μ:=fun _ => sphereUniform) (K a b)
    _ = _ := by
      rw [show (coherentScalar V z:ℂ) = ∏ _ : V, ((z:ℂ)+1) by simp [coherentScalar]]
      simp only [coherentSiteMoment,prod_mul_distrib,K]
      ring

theorem coherentSiteMoment_one (z : ℕ) (i j : Fin (z+1)) :
    coherentSiteMoment z (fun _ => 1) i j = if i=j then 1 else 0 := by
  rw [coherentSiteMoment]
  simp only [mul_one]
  rw [coherent_resolution_entry]
  by_cases h : i=j
  · simp [h,show (z:ℂ)+1≠0 by exact_mod_cast (Nat.succ_ne_zero z)]
  · simp [h]

omit [LinearOrder V] in
private theorem product_delta {z : ℕ} (a b : Occupancy V z) :
    (∏ v, (if a v=b v then 1 else 0 : ℂ)) = if a=b then 1 else 0 := by
  classical
  by_cases he : a=b
  · subst b
    simp
  · obtain ⟨v,hv⟩ : ∃ v, a v≠b v := by
      by_contra! h
      exact he (funext h)
    rw [if_neg he]
    exact prod_eq_zero (mem_univ v) (if_neg hv)

theorem coherentDensity_integral {z : ℕ} (A : Occupancy V z → ℂ) :
    (∫ n : Directions V, coherentDensity A n ∂sphereProduct V) = ∑ a, normSq (A a) := by
  classical
  have h := coherentTensor_moment A (fun _ _ => 1) (fun _ => continuous_const)
  simp only [prod_const_one,mul_one,coherentSiteMoment_one,product_delta,mul_ite,mul_zero,
    sum_ite_eq,mem_univ,if_true,←normSq_eq_conj_mul_self] at h
  have hc : Complex.ofReal (∫ n : Directions V, coherentDensity A n ∂sphereProduct V) =
      Complex.ofReal (∑ a, normSq (A a)) := calc
    _ = ∫ n : Directions V, Complex.ofReal (coherentDensity A n) ∂sphereProduct V :=
      integral_ofReal.symm
    _ = ∑ a, Complex.ofReal (normSq (A a)) := h
    _ = _ := (Complex.ofReal_sum _ _).symm
  exact Complex.ofReal_injective hc

noncomputable def finiteCoherentLaw {z : ℕ} (A : Occupancy V z → ℂ) : Measure (Directions V) :=
  (sphereProduct V).withDensity (fun n => ENNReal.ofReal (coherentDensity A n))

/-- The coherent law of a unit physical finite tensor is a genuine
probability measure on the original product of uniform spheres. -/
theorem finiteCoherentLaw_probability {z : ℕ} (ψ : State V z) (hψ : LocalSymmetry ψ)
    (hu : (∑ w, normSq (ψ w))=1) :
    IsProbabilityMeasure (finiteCoherentLaw (occupationCoeff ψ)) := by
  constructor
  rw [finiteCoherentLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (sphereProduct_integrable_continuous
      (continuous_coherentDensity (occupationCoeff ψ)))
      (ae_of_all _ (coherentDensity_nonneg (occupationCoeff ψ))),
    coherentDensity_integral,occupationCoeff_norm ψ hψ,hu,ENNReal.ofReal_one]

#print axioms coherentQuadratic_eq_overlap
#print axioms coherentDensity_physical
#print axioms coherentTensor_moment
#print axioms coherentDensity_integral
#print axioms finiteCoherentLaw_probability

end AKLT.FiniteTensor
