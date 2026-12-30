import NT.MathematicalPhysics.Aklt.SphereHeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

open Complex MeasureTheory
open scoped ComplexConjugate BigOperators

namespace AKLT

noncomputable def exchangeYZ : E3 ≃ₗᵢ[ℝ] E3 :=
  coordinateIso (Equiv.swap (1:Fin 3) 2) (fun _ => 1) (by simp)

@[simp] theorem exchangeYZ_zero (x : E3) : exchangeYZ x 0=x 0 := by
  change 1*x (Equiv.swap (1:Fin 3) 2 0)=x 0
  rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 3)≠1)
    (by decide : (0:Fin 3)≠2),one_mul]

@[simp] theorem exchangeYZ_one (x : E3) : exchangeYZ x 1=x 2 := by
  change 1*x (Equiv.swap (1:Fin 3) 2 1)=x 2
  rw [Equiv.swap_apply_left,one_mul]

@[simp] theorem exchangeYZ_two (x : E3) : exchangeYZ x 2=x 1 := by
  change 1*x (Equiv.swap (1:Fin 3) 2 2)=x 1
  rw [Equiv.swap_apply_right,one_mul]

noncomputable def rotateXY (a b : ℝ) (h : a^2+b^2=1) : E3 ≃ₗᵢ[ℝ] E3 :=
  (exchangeYZ.trans (rotateXZ a b h)).trans exchangeYZ

@[simp] theorem rotateXY_zero (a b : ℝ) (h : a^2+b^2=1) (x : E3) :
    rotateXY a b h x 0 = a*x 0-b*x 1 := by
  change exchangeYZ (mixXZ a b (exchangeYZ x)) 0 = _
  simp

@[simp] theorem rotateXY_one (a b : ℝ) (h : a^2+b^2=1) (x : E3) :
    rotateXY a b h x 1 = b*x 0+a*x 1 := by
  change exchangeYZ (mixXZ a b (exchangeYZ x)) 1 = _
  simp

@[simp] theorem rotateXY_two (a b : ℝ) (h : a^2+b^2=1) (x : E3) :
    rotateXY a b h x 2 = x 2 := by
  change exchangeYZ (mixXZ a b (exchangeYZ x)) 2 = _
  simp

/-- The transverse Bloch coordinate, with the normalization of
the cross term in a spinor density matrix. -/
noncomputable def transverse (n : Sphere) : ℂ := ((sxCoord n:ℂ)+(syCoord n:ℂ)*I)/2

theorem transverse_rotates (a b : ℝ) (h : a^2+b^2=1) (n : Sphere) :
    transverse (restrictSphere (rotateXY a b h) n) =
      ((a:ℂ)+(b:ℂ)*I)*transverse n := by
  have hx : sxCoord (restrictSphere (rotateXY a b h) n) =
      a*sxCoord n-b*syCoord n := rotateXY_zero a b h n.val
  have hy : syCoord (restrictSphere (rotateXY a b h) n) =
      b*sxCoord n+a*syCoord n := rotateXY_one a b h n.val
  rw [transverse,hx,hy,transverse]
  push_cast
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem szCoord_rotateXY (a b : ℝ) (h : a^2+b^2=1) (n : Sphere) :
    szCoord (restrictSphere (rotateXY a b h) n)=szCoord n :=
  rotateXY_two a b h n.val

private theorem unit_phase_power_neg (k : ℕ) (hk : 0<k) :
    ∃ q : ℂ, normSq q=1 ∧ q^k=-1 := by
  let θ := Real.pi/(k:ℝ)
  let q := Complex.exp ((θ:ℂ)*I)
  refine ⟨q,?_,?_⟩
  · simp [q,normSq_eq_norm_sq]
  · unfold q
    rw [←Complex.exp_nat_mul]
    have h : (k:ℂ) * ((θ:ℂ)*I) = (Real.pi:ℂ)*I := by
      dsimp [θ]
      push_cast
      have hn : (k:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
      field_simp
    rw [h,Complex.exp_pi_mul_I]

/-- Nonzero azimuthal powers integrate to zero, also in the
presence of an arbitrary factor depending only on height. This
uses the actual rotation-invariant sphere measure. -/
theorem sphere_azimuth_zero (k : ℕ) (hk : 0<k) (f : ℝ → ℂ) :
    (∫ n : Sphere, transverse n^k*f (szCoord n) ∂sphereUniform)=0 := by
  obtain ⟨q,hq,hpow⟩ := unit_phase_power_neg k hk
  have hrot : q.re^2+q.im^2=1 := by
    simpa only [normSq_apply,pow_two] using hq
  let e := rotateXY q.re q.im hrot
  let m := restrictSphere e
  have h := (sphereUniform_preserving e).integral_comp m.measurableEmbedding
    (fun n => transverse n^k*f (szCoord n))
  change (∫ n : Sphere, transverse (m n)^k*f (szCoord (m n)) ∂sphereUniform)=_ at h
  have hQ : (q.re:ℂ)+(q.im:ℂ)*I=q := Complex.re_add_im q
  have he (n : Sphere) :
      transverse (m n)^k*f (szCoord (m n)) = -(transverse n^k*f (szCoord n)) := by
    rw [transverse_rotates,szCoord_rotateXY,hQ,mul_pow,hpow,neg_one_mul,neg_mul]
  simp_rw [he,integral_neg] at h
  exact neg_eq_self.mp h

theorem sphere_conj_azimuth_zero (k : ℕ) (hk : 0<k) (f : ℝ → ℂ) :
    (∫ n : Sphere, (conj (transverse n))^k*f (szCoord n) ∂sphereUniform)=0 := by
  obtain ⟨q,hq,hpow⟩ := unit_phase_power_neg k hk
  have hrot : q.re^2+q.im^2=1 := by
    simpa only [normSq_apply,pow_two] using hq
  let e := rotateXY q.re q.im hrot
  let m := restrictSphere e
  have h := (sphereUniform_preserving e).integral_comp m.measurableEmbedding
    (fun n => (conj (transverse n))^k*f (szCoord n))
  change (∫ n : Sphere, (conj (transverse (m n)))^k*f (szCoord (m n)) ∂sphereUniform)=_ at h
  have hQ : (q.re:ℂ)+(q.im:ℂ)*I=q := Complex.re_add_im q
  have hconj : (conj q)^k = -1 := by rw [←map_pow,hpow,map_neg,map_one]
  have he (n : Sphere) :
      (conj (transverse (m n)))^k*f (szCoord (m n)) =
        -((conj (transverse n))^k*f (szCoord n)) := by
    rw [transverse_rotates,szCoord_rotateXY,hQ,map_mul,mul_pow,hconj,neg_one_mul,neg_mul]
  simp_rw [he,integral_neg] at h
  exact neg_eq_self.mp h

#print axioms sphere_azimuth_zero
#print axioms sphere_conj_azimuth_zero

end AKLT
