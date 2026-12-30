import NT.MathematicalPhysics.Aklt.CoherentResolution

open MeasureTheory
open scoped BigOperators

namespace AKLT

theorem sphereBeta_succ_left (a b : ℕ) :
    sphereBeta (a+1) b = ((a:ℝ)+1)/((a:ℝ)+b+2)*sphereBeta a b := by
  rw [sphereBeta_value,sphereBeta_value,show a+1+b+1=a+b+1+1 by omega]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.cast_add]
  field_simp; ring

/-- Multiplication by physical height has the exact beta-moment
shift, not a separately assumed spin-symbol rule. -/
theorem sphereBeta_z_weight (a b : ℕ) :
    (∫ n : Sphere, szCoord n*(height01 n^a*(1-height01 n)^b) ∂sphereUniform) =
      (2*((a:ℝ)+1)/((a:ℝ)+b+2)-1)*sphereBeta a b := by
  let X (n : Sphere) := height01 n^(a+1)*(1-height01 n)^b
  let Y (n : Sphere) := height01 n^a*(1-height01 n)^b
  have he (n : Sphere) : szCoord n*Y n = 2*X n-Y n := by
    dsimp [X,Y]
    rw [pow_succ]
    unfold height01
    ring
  have hI (k : ℕ) : Integrable (fun n : Sphere =>
      height01 n^k*(1-height01 n)^b) sphereUniform :=
    sphere_integrable_continuous ((continuous_height01.pow k).mul
      ((continuous_const.sub continuous_height01).pow b))
  change (∫ n : Sphere, szCoord n*Y n ∂sphereUniform) = _
  simp_rw [he]
  rw [integral_sub (show Integrable (fun n : Sphere => 2*X n) sphereUniform
    from (hI (a+1)).const_mul _) (hI a),integral_const_mul]
  change 2*sphereBeta (a+1) b-sphereBeta a b = _
  rw [sphereBeta_succ_left]
  ring

theorem coherent_z_diagonal_real (z i : ℕ) (hi : i≤z) :
    (z.choose i:ℝ)*(∫ n : Sphere, szCoord n*(height01 n^i*(1-height01 n)^(z-i))
      ∂sphereUniform) = (2*(i:ℝ)-z)/(((z:ℝ)+1)*((z:ℝ)+2)) := by
  rw [sphereBeta_z_weight]
  have h := coherent_diagonal_integral z i hi
  have hcast : ((i:ℝ)+((z-i:ℕ):ℝ)) = z := by exact_mod_cast Nat.add_sub_cancel' hi
  calc
    _ = (2*((i:ℝ)+1)/((z:ℝ)+2)-1)*((z.choose i:ℝ)*sphereBeta i (z-i)) := by
      rw [hcast]
      ring
    _ = _ := by rw [h]; field_simp; ring

/-- The exact integrated z-spin symbol. After multiplying by the
resolution factor z+1, the diagonal is (i-z/2)/(z/2+1) in the
basis with i up-spin factors. -/
theorem coherent_z_symbol (z : ℕ) (i j : Fin (z+1)) :
    (∫ n : Sphere, (szCoord n:ℂ)*coherentSphereEntry z i j n ∂sphereUniform) =
      if i=j then ((2*(i.val:ℂ)-(z:ℂ))/(((z:ℂ)+1)*((z:ℂ)+2))) else 0 := by
  classical
  by_cases h : i=j
  · subst j
    simp only [if_true,coherent_entry_diagonal]
    have he (n : Sphere) : (szCoord n:ℂ)*Complex.ofReal
        ((z.choose i.val:ℝ)*(height01 n^i.val*(1-height01 n)^(z-i.val))) =
        (z.choose i.val:ℂ)*Complex.ofReal
          (szCoord n*(height01 n^i.val*(1-height01 n)^(z-i.val))) := by
      push_cast
      ring
    simp_rw [he]
    let f (n : Sphere) : ℝ := szCoord n*(height01 n^i.val*(1-height01 n)^(z-i.val))
    calc
      _ = (z.choose i.val:ℂ)*(∫ n : Sphere, Complex.ofReal (f n) ∂sphereUniform) :=
        integral_const_mul _ _
      _ = (z.choose i.val:ℂ)*Complex.ofReal (∫ n : Sphere, f n ∂sphereUniform) :=
        congrArg (fun v : ℂ => (z.choose i.val:ℂ)*v) integral_ofReal
      _ = _ := by
        simpa only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_add,
          Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_natCast] using congrArg Complex.ofReal
          (coherent_z_diagonal_real z i.val (Nat.le_of_lt_succ i.isLt))
  · rw [if_neg h]
    exact coherent_entry_weighted_offdiag z i j h (fun u => (u:ℂ))

#print axioms coherent_z_symbol

end AKLT
