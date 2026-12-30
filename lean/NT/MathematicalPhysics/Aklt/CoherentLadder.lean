import NT.MathematicalPhysics.Aklt.CoherentZSymbol

open MeasureTheory Complex
open scoped BigOperators ComplexConjugate

namespace AKLT

theorem transverse_normSq (n : Sphere) :
    normSq (transverse n) = height01 n*(1-height01 n) := by
  rw [transverse,normSq_div]
  simp [normSq_apply,Complex.mul_re,Complex.mul_im,height01]
  linear_combination (1/4:ℝ)*sphere_coord_identity n

theorem transverse_mul_conj_power (n : Sphere) (k : ℕ) (hk : 0<k) :
    transverse n*(conj (transverse n))^k =
      (conj (transverse n))^(k-1)*Complex.ofReal (height01 n*(1-height01 n)) := by
  nth_rewrite 1 [show k=k-1+1 by omega]
  rw [pow_succ,←transverse_normSq,←Complex.mul_conj]
  ac_rfl

/-- The adjacent occupation matrix element after the one surviving
transverse beta integral. -/
theorem adjacent_beta_coefficient (z j : ℕ) (hj : j+1≤z) :
    2*Real.sqrt (z.choose (j+1):ℝ)*Real.sqrt (z.choose j:ℝ)*sphereBeta (j+1) (z-j) =
      2*Real.sqrt (((j:ℝ)+1)*((z:ℝ)-j))/(((z:ℝ)+1)*((z:ℝ)+2)) := by
  let A := ((j+1).factorial:ℝ)
  let B := ((z-j).factorial:ℝ)
  let F := (z.factorial:ℝ)
  let ci := (z.choose (j+1):ℝ)
  let cj := (z.choose j:ℝ)
  let u := (j:ℝ)+1
  let v := (z:ℝ)-j
  have hv : 0≤v := by dsimp [v]; exact sub_nonneg.mpr (by exact_mod_cast (show j≤z by omega))
  have hc1 : ci*A*((z-(j+1)).factorial:ℝ)=F := by
    dsimp [ci,A,F]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hc2 : cj*(j.factorial:ℝ)*B=F := by
    dsimp [cj,B,F]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show j≤z by omega)
  have hA : A=u*(j.factorial:ℝ) := by
    simp only [A,u,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have hB : B=v*((z-(j+1)).factorial:ℝ) := by
    dsimp [B,v]
    have he : z-j=(z-(j+1))+1 := by omega
    rw [he,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.cast_sub hj,Nat.cast_succ]
    ring
  have hci : ci*A*B = F*v := by rw [hB]; linear_combination v*hc1
  have hcj : cj*A*B = F*u := by rw [hA]; linear_combination u*hc2
  have hscale : Real.sqrt ci*Real.sqrt cj*A*B=F*Real.sqrt (u*v) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    calc
      _ = (ci*A*B)*(cj*A*B) := by
        simp only [mul_pow,Real.sq_sqrt (show 0≤ci by positivity),
          Real.sq_sqrt (show 0≤cj by positivity)]
        ring
      _ = _ := by
        rw [hci,hcj,mul_pow,Real.sq_sqrt (mul_nonneg (by dsimp [u]; positivity) hv)]
        ring
  have hβ : sphereBeta (j+1) (z-j) = A*B/(((z:ℝ)+2)*(((z:ℝ)+1)*F)) := by
    rw [sphereBeta_value,show j+1+(z-j)+1=z+2 by omega]
    change A*B/((z+2).factorial:ℝ)=_
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,F]
    rw [show (z:ℝ)+1+1=(z:ℝ)+2 by ring]
  change 2*Real.sqrt ci*Real.sqrt cj*sphereBeta (j+1) (z-j) =
    2*Real.sqrt (u*v)/(((z:ℝ)+1)*((z:ℝ)+2))
  rw [hβ]
  have hF : F≠0 := by dsimp [F]; positivity
  calc
    _ = (2*(Real.sqrt ci*Real.sqrt cj*A*B))/(((z:ℝ)+2)*(((z:ℝ)+1)*F)) := by ring
    _ = _ := by rw [hscale]; field_simp

/-- The surviving ladder-mode entry of the coherent matrix, computed
on the actual uniform sphere. Its conjugate gives the other ladder
direction. Multiplying by z+1 yields the spin-(z/2) raising matrix
divided by z/2+1. -/
theorem coherent_ladder_integral (z : ℕ) (i j : Fin (z+1)) :
    (∫ n : Sphere, (2*transverse n)*coherentSphereEntry z i j n ∂sphereUniform) =
      if i.val=j.val+1 then
        Complex.ofReal (2*Real.sqrt (((j.val:ℝ)+1)*((z:ℝ)-j.val))/
          (((z:ℝ)+1)*((z:ℝ)+2))) else 0 := by
  classical
  let c : ℂ := 2*(coherentScale z i:ℂ)*(coherentScale z j:ℂ)
  by_cases h : i.val≤j.val
  · rw [if_neg (by omega)]
    let f (t : ℝ) : ℂ := c*Complex.ofReal (((1+t)/2)^i.val*(1-(1+t)/2)^(z-j.val))
    have he (n : Sphere) :
        (2*transverse n)*coherentSphereEntry z i j n =
          transverse n^(j.val-i.val+1)*f (szCoord n) := by
      simp only [coherentSphereEntry,if_pos h,f,c,height01,pow_succ]
      ring
    simp_rw [he]
    exact sphere_azimuth_zero _ (by omega) f
  · have hk : 0 < i.val-j.val := by omega
    let g (n : Sphere) : ℝ := height01 n^(j.val+1)*(1-height01 n)^(z-i.val+1)
    have he (n : Sphere) :
        (2*transverse n)*coherentSphereEntry z i j n =
          c*((conj (transverse n))^(i.val-j.val-1)*Complex.ofReal (g n)) := by
      simp only [coherentSphereEntry,if_neg h,c,g,pow_succ]
      calc
        _ = c*((transverse n*(conj (transverse n))^(i.val-j.val))*
          Complex.ofReal (height01 n^j.val*(1-height01 n)^(z-i.val))) := by ring
        _ = _ := by rw [transverse_mul_conj_power _ _ hk]; push_cast; ring
    simp_rw [he]
    by_cases h' : i.val=j.val+1
    · rw [if_pos h',show i.val-j.val-1=0 by omega]
      simp only [pow_zero,one_mul]
      calc
        _ = c*∫ n : Sphere, Complex.ofReal (g n) ∂sphereUniform := integral_const_mul _ _
        _ = c*Complex.ofReal (∫ n : Sphere, g n ∂sphereUniform) :=
          congrArg (fun v : ℂ => c*v) (integral_ofReal (μ:=sphereUniform) (f:=g))
        _ = c*Complex.ofReal (sphereBeta (j.val+1) (z-j.val)) := by
          have hg : z-i.val+1=z-j.val := by have hi := i.isLt; omega
          simp [g,sphereBeta,hg]
        _ = _ := by
          have hi : j.val+1≤z := h'.symm ▸ Nat.le_of_lt_succ i.isLt
          have hB := adjacent_beta_coefficient z j.val hi
          have hiS : coherentScale z i = Real.sqrt (z.choose (j.val+1):ℝ) := by
            simp only [coherentScale,h']
          rw [show c=Complex.ofReal (2*Real.sqrt (z.choose (j.val+1):ℝ)*
              Real.sqrt (z.choose j.val:ℝ)) by
            unfold c
            rw [hiS]
            simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,coherentScale]]
          rw [←Complex.ofReal_mul,hB]
    · rw [if_neg h']
      let f (t : ℝ) : ℂ := c*Complex.ofReal (((1+t)/2)^(j.val+1)*(1-(1+t)/2)^(z-i.val+1))
      have hf (n : Sphere) : c*((conj (transverse n))^(i.val-j.val-1)*Complex.ofReal (g n)) =
          (conj (transverse n))^(i.val-j.val-1)*f (szCoord n) := by
        simp only [g,f,height01]
        ring
      simp_rw [hf]
      exact sphere_conj_azimuth_zero _ (by omega) f

theorem coherent_entry_conj (z : ℕ) (i j : Fin (z+1)) (n : Sphere) :
    conj (coherentSphereEntry z i j n)=coherentSphereEntry z j i n := by
  by_cases he : i=j
  · subst j
    rw [coherent_entry_diagonal,Complex.conj_ofReal]
  · have hn : i.val≠j.val := fun hh => he (Fin.ext hh)
    by_cases h : i.val < j.val
    · simp only [coherentSphereEntry,if_pos h.le,if_neg (not_le.mpr h),
        map_mul,map_pow,Complex.conj_ofReal]
      ac_rfl
    · have hl : j.val < i.val := by omega
      simp only [coherentSphereEntry,if_neg (not_le.mpr hl),if_pos hl.le,
        map_mul,map_pow,Complex.conj_ofReal,Complex.conj_conj]
      ac_rfl

/-- The opposite ladder symbol is the adjoint of the raising
symbol on the same normalized sphere law. -/
theorem coherent_lower_integral (z : ℕ) (i j : Fin (z+1)) :
    (∫ n : Sphere, (2*conj (transverse n))*coherentSphereEntry z i j n ∂sphereUniform) =
      if j.val=i.val+1 then
        Complex.ofReal (2*Real.sqrt (((i.val:ℝ)+1)*((z:ℝ)-i.val))/
          (((z:ℝ)+1)*((z:ℝ)+2))) else 0 := by
  let f (n : Sphere) := (2*transverse n)*coherentSphereEntry z j i n
  have he : (∫ n : Sphere, (2*conj (transverse n))*coherentSphereEntry z i j n ∂sphereUniform) =
      conj (∫ n : Sphere, f n ∂sphereUniform) := by
    calc
      _ = ∫ n : Sphere, conj (f n) ∂sphereUniform :=
        integral_congr_ae (ae_of_all _ (fun n => by simp only [f,map_mul,map_ofNat,coherent_entry_conj]))
      _ = _ := integral_conj
  rw [he]
  have h : (∫ n : Sphere, f n ∂sphereUniform) = _ := coherent_ladder_integral z j i
  rw [h]
  by_cases hk : j.val=i.val+1 <;>
    simp only [hk,if_true,if_false,map_zero,Complex.conj_ofReal]

#print axioms coherent_ladder_integral
#print axioms coherent_lower_integral

end AKLT
