import NT.MathematicalPhysics.Aklt.SpherePolynomial
import NT.MathematicalPhysics.Aklt.SphereAzimuth

open MeasureTheory Complex
open scoped ComplexConjugate BigOperators

namespace AKLT

noncomputable def coherentScale (z : ℕ) (i : Fin (z+1)) : ℝ :=
  Real.sqrt (z.choose i)

/-- Spin-z/2 coherent amplitudes in the orthonormal occupation basis. -/
noncomputable def coherentAmplitude (z : ℕ) (x : Spinor) (i : Fin (z+1)) : ℂ :=
  (coherentScale z i:ℂ)*x.u^i.val*x.v^(z-i.val)

theorem coherentAmplitude_normSq (z : ℕ) (x : Spinor) (i : Fin (z+1)) :
    normSq (coherentAmplitude z x i) =
      (z.choose i.val:ℝ)*normSq x.u^i.val*normSq x.v^(z-i.val) := by
  simp only [coherentAmplitude,normSq_mul,map_pow,normSq_ofReal,coherentScale,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- The coefficient vector used to form each coherent matrix is a
unit vector when the original spinor is normalized. -/
theorem coherentAmplitude_unit (z : ℕ) (x : Spinor) (hx : x.mass=1) :
    ∑ i : Fin (z+1), normSq (coherentAmplitude z x i) = 1 := by
  simp only [coherentAmplitude_normSq]
  let f (i : ℕ) : ℝ := (z.choose i:ℝ)*normSq x.u^i*normSq x.v^(z-i)
  change (∑ i : Fin (z+1), f i.val)=1
  rw [Fin.sum_univ_eq_sum_range f (z+1)]
  have he : ∑ i ∈ Finset.range (z+1), f i = (x.mass)^z := by
    rw [Spinor.mass,add_pow]
    exact Finset.sum_congr rfl (fun i _ => by dsimp [f]; ring)
  rw [he,hx,one_pow]

/-- Coherent rank-one matrix entries as functions of the direction
itself, so there is no phase or chart choice in the integrals. -/
noncomputable def coherentSphereEntry (z : ℕ) (i j : Fin (z+1)) (n : Sphere) : ℂ :=
  (coherentScale z i:ℂ)*(coherentScale z j:ℂ)*
    if i.val≤j.val then
      ((height01 n^i.val*(1-height01 n)^(z-j.val):ℝ):ℂ)*transverse n^(j.val-i.val)
    else
      ((height01 n^j.val*(1-height01 n)^(z-i.val):ℝ):ℂ)*(conj (transverse n))^(i.val-j.val)

theorem spinor_direction_components (x : Spinor) (n : Sphere) (hx : x.mass=1)
    (hb : x.bloch=direction n) :
    normSq x.u=height01 n ∧ normSq x.v=1-height01 n ∧ conj x.u*x.v=transverse n := by
  have h₀ := congrFun hb 0
  have h₁ := congrFun hb 1
  have h₂ := congrFun hb 2
  change 2*(conj x.u*x.v).re = sxCoord n at h₀
  change 2*(conj x.u*x.v).im = syCoord n at h₁
  change normSq x.u-normSq x.v = szCoord n at h₂
  change normSq x.u+normSq x.v=1 at hx
  refine ⟨?_,?_,?_⟩
  · unfold height01
    linarith only [h₂,hx]
  · unfold height01
    linarith only [h₂,hx]
  · have h : (sxCoord n:ℂ)+(syCoord n:ℂ)*I=2*(conj x.u*x.v) := by
      apply Complex.ext
      · simpa [Complex.mul_re] using h₀.symm
      · simpa [Complex.mul_im] using h₁.symm
    rw [transverse,h]
    ring

theorem coherentSphereEntry_eq_amplitude (z : ℕ) (i j : Fin (z+1)) (x : Spinor)
    (n : Sphere) (hx : x.mass=1) (hb : x.bloch=direction n) :
    coherentSphereEntry z i j n = coherentAmplitude z x i * conj (coherentAmplitude z x j) := by
  obtain ⟨hU,hV,hC⟩ := spinor_direction_components x n hx hb
  have hD : x.u*conj x.v=conj (transverse n) := by rw [←hC,map_mul,conj_conj]
  have hi : i.val≤z := Nat.le_of_lt_succ i.isLt
  have hj : j.val≤z := Nat.le_of_lt_succ j.isLt
  by_cases h : i.val≤j.val
  · have hju : (conj x.u)^j.val = (conj x.u)^i.val*(conj x.u)^(j.val-i.val) := by
      rw [←pow_add,Nat.add_sub_cancel' h]
    have hiv : x.v^(z-i.val)=x.v^(z-j.val)*x.v^(j.val-i.val) := by
      rw [←pow_add,show z-j.val+(j.val-i.val)=z-i.val by omega]
    simp only [coherentSphereEntry,if_pos h,coherentAmplitude,map_mul,map_pow,Complex.conj_ofReal]
    rw [←hV,←hU]
    push_cast
    rw [hju,hiv,←hC,←Complex.mul_conj x.u,←Complex.mul_conj x.v]
    simp only [mul_pow]
    ac_rfl
  · have hij : j.val ≤ i.val := by omega
    have hiu : x.u^i.val = x.u^j.val*x.u^(i.val-j.val) := by
      rw [←pow_add,Nat.add_sub_cancel' hij]
    have hjv : (conj x.v)^(z-j.val)=(conj x.v)^(z-i.val)*(conj x.v)^(i.val-j.val) := by
      rw [←pow_add,show z-i.val+(i.val-j.val)=z-j.val by omega]
    simp only [coherentSphereEntry,if_neg h,coherentAmplitude,map_mul,map_pow,Complex.conj_ofReal]
    rw [←hV,←hU]
    push_cast
    rw [hiu,hjv,←hD,←Complex.mul_conj x.u,←Complex.mul_conj x.v]
    simp only [mul_pow]
    ac_rfl

theorem coherent_entry_diagonal (z : ℕ) (i : Fin (z+1)) (n : Sphere) :
    coherentSphereEntry z i i n =
      Complex.ofReal ((z.choose i.val:ℝ)*(height01 n^i.val*(1-height01 n)^(z-i.val))) := by
  have hs : (coherentScale z i:ℂ)*(coherentScale z i:ℂ) = (z.choose i:ℂ) := by
    rw [←Complex.ofReal_mul,coherentScale,Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  simp only [coherentSphereEntry,le_rfl,if_true,Nat.sub_self,pow_zero,mul_one,hs,
    Complex.ofReal_mul,Complex.ofReal_natCast]

/-- Multiplying a non-diagonal coherent entry by any height factor
still leaves a nonzero azimuthal mode and zero integral. -/
theorem coherent_entry_weighted_offdiag (z : ℕ) (i j : Fin (z+1))
    (hij : i≠j) (g : ℝ → ℂ) :
    (∫ n : Sphere, g (szCoord n)*coherentSphereEntry z i j n ∂sphereUniform)=0 := by
  let c : ℂ := (coherentScale z i:ℂ)*(coherentScale z j:ℂ)
  by_cases h : i.val≤j.val
  · have hlt : i.val < j.val := lt_of_le_of_ne h (fun he => hij (Fin.ext he))
    let f (t : ℝ) : ℂ := c*g t*Complex.ofReal (((1+t)/2)^i.val*(1-(1+t)/2)^(z-j.val))
    have he (n : Sphere) : g (szCoord n)*coherentSphereEntry z i j n =
        transverse n^(j.val-i.val)*f (szCoord n) := by
      simp only [coherentSphereEntry,if_pos h,f,height01,c]
      ring
    simp_rw [he]
    exact sphere_azimuth_zero _ (Nat.sub_pos_of_lt hlt) f
  · have hlt : j.val < i.val := by omega
    let f (t : ℝ) : ℂ := c*g t*Complex.ofReal (((1+t)/2)^j.val*(1-(1+t)/2)^(z-i.val))
    have he (n : Sphere) : g (szCoord n)*coherentSphereEntry z i j n =
        (conj (transverse n))^(i.val-j.val)*f (szCoord n) := by
      simp only [coherentSphereEntry,if_neg h,f,height01,c]
      ring
    simp_rw [he]
    exact sphere_conj_azimuth_zero _ (Nat.sub_pos_of_lt hlt) f

/-- The exact single-site coherent resolution on the normalized
sphere measure. The unweighted rank-one matrix averages to
identity/(z+1); no angular chart or Haar premise is added. -/
theorem coherent_resolution_entry (z : ℕ) (i j : Fin (z+1)) :
    (∫ n : Sphere, coherentSphereEntry z i j n ∂sphereUniform) =
      if i=j then (1:ℂ)/((z:ℂ)+1) else 0 := by
  classical
  by_cases hij : i=j
  · subst j
    let f (n : Sphere) : ℝ := height01 n^i.val*(1-height01 n)^(z-i.val)
    rw [if_pos rfl]
    calc
      _ = ∫ n : Sphere, (z.choose i.val:ℂ)*Complex.ofReal (f n) ∂sphereUniform :=
        integral_congr_ae (ae_of_all _ (fun n => by
          rw [coherent_entry_diagonal,Complex.ofReal_mul,Complex.ofReal_natCast]))
      _ = (z.choose i.val:ℂ)*(∫ n : Sphere, Complex.ofReal (f n) ∂sphereUniform) :=
        integral_const_mul _ _
      _ = (z.choose i.val:ℂ)*Complex.ofReal (sphereBeta i.val (z-i.val)) :=
        congrArg (fun v : ℂ => (z.choose i.val:ℂ)*v) integral_ofReal
      _ = _ := by
        simpa only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_add,
          Complex.ofReal_natCast] using congrArg Complex.ofReal
          (coherent_diagonal_integral z i.val (Nat.le_of_lt_succ i.isLt))
  · rw [if_neg hij]
    simpa only [one_mul] using coherent_entry_weighted_offdiag z i j hij (fun _ => 1)

#print axioms coherentAmplitude_unit
#print axioms coherentSphereEntry_eq_amplitude
#print axioms coherent_resolution_entry
#print axioms coherent_entry_weighted_offdiag

end AKLT
