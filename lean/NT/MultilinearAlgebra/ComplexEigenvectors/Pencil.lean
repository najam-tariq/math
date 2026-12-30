import NT.MultilinearAlgebra.ComplexEigenvectors.Cubic

open Finset
open scoped BigOperators

namespace Qi.ComplexCubic

noncomputable def cGrad (X Y Z : ℂ) : V :=
  ![Y^2+2*(1-w)*X*Z,2*X*Y,(1-w)*X^2]
noncomputable def dGrad (X Y Z : ℂ) : V :=
  ![(1-wb)*Z^2,2*Z*Y,Y^2+2*(1-wb)*X*Z]

theorem fermat_algebra (X Y Z : ℂ) (i : Fin 3) :
    let s := X+Z
    let t := w*X+wb*Z
    (![s^2+Y^2-w*t^2,2*s*Y,s^2+Y^2-wb*t^2] : V) i =
      cGrad X Y Z i + dGrad X Y Z i := by
  dsimp [cGrad,dGrad]
  fin_cases i
  · change (X+Z)^2+Y^2-w*(w*X+wb*Z)^2 =
      Y^2+2*(1-w)*X*Z+(1-wb)*Z^2
    unfold w wb
    linear_combination (((3-eta)*X^2+(2*eta-2)*X*Z+(-1-eta)*Z^2)/8)*eta_sq
  · change 2*(X+Z)*Y = 2*X*Y+2*Z*Y
    ring
  · change (X+Z)^2+Y^2-wb*(w*X+wb*Z)^2 =
      (1-w)*X^2+(Y^2+2*(1-wb)*X*Z)
    unfold w wb
    linear_combination (((eta-1)*X^2+(-2-2*eta)*X*Z+(3+eta)*Z^2)/8)*eta_sq

theorem real_cubic_algebra (X Y Z : ℂ) (i : Fin 3) :
    let s := X+Z
    let t := w*X+wb*Z
    (3:ℂ)*(![dS s t Y+w*dT s t Y,dY s t Y,dS s t Y+wb*dT s t Y] : V) i =
      eta*(cGrad X Y Z i-dGrad X Y Z i) := by
  dsimp
  fin_cases i
  · change 3*(dS (X+Z) (w*X+wb*Z) Y+w*dT (X+Z) (w*X+wb*Z) Y) =
      eta*(Y^2+2*(1-w)*X*Z-(1-wb)*Z^2)
    unfold dS dT w wb
    linear_combination (3*(1+eta)*(X^2+Z^2)/8+3*(1-eta)*X*Z/4)*eta_sq
  · change 3*dY (X+Z) (w*X+wb*Z) Y = eta*(2*X*Y-2*Z*Y)
    unfold dY w wb
    ring
  · change 3*(dS (X+Z) (w*X+wb*Z) Y+wb*dT (X+Z) (w*X+wb*Z) Y) =
      eta*((1-w)*X^2-(Y^2+2*(1-wb)*X*Z))
    unfold dS dT w wb
    linear_combination (3*(1-eta)*(X^2+Z^2)/8+3*(1+eta)*X*Z/4)*eta_sq

def squares (x : V) : V := fun i => x i^2

theorem half_pull_fermat (X Y Z : ℂ) (i : Fin 3) :
    pull (squares (lin X Y Z)) i / 2 = cGrad X Y Z i+dGrad X Y Z i := by
  rw [← fermat_algebra]
  fin_cases i
  · change ((X+Z+Y)^2+(X+Z-Y)^2-(r:ℂ)*w*(-(r:ℂ)*(w*X+wb*Z))^2)/2 =
      (X+Z)^2+Y^2-w*(w*X+wb*Z)^2
    linear_combination (-w*(w*X+wb*Z)^2/2)*r_cubeC
  · change ((X+Z+Y)^2-(X+Z-Y)^2)/2 = 2*(X+Z)*Y
    ring
  · change ((X+Z+Y)^2+(X+Z-Y)^2-(r:ℂ)*wb*(-(r:ℂ)*(w*X+wb*Z))^2)/2 =
      (X+Z)^2+Y^2-wb*(w*X+wb*Z)^2
    linear_combination (-wb*(w*X+wb*Z)^2/2)*r_cubeC

theorem half_pull_tensor_raw (X Y Z : ℂ) (i : Fin 3) :
    let s := X+Z
    let t := w*X+wb*Z
    pull (fun j => contraction ℂ tensor (lin X Y Z) j) i/2 =
      (3/(q:ℂ))*(![dS s t Y+w*dT s t Y,dY s t Y,dS s t Y+wb*dT s t Y] : V) i := by
  let s := X+Z
  let t := w*X+wb*Z
  let c (j : Fin 3) := contraction ℂ tensor (lin X Y Z) j
  have h₀ : c 0 = (6/(q:ℂ))*((1/2)*dS s t Y+(1/2)*dY s t Y) := by
    dsimp only [c]
    rw [contraction_formula,dot_at_s,dot_at_t,dot_at_y]
    norm_num [sv,tv,yv,s,t]
  have h₁ : c 1 = (6/(q:ℂ))*((1/2)*dS s t Y-(1/2)*dY s t Y) := by
    dsimp only [c]
    rw [contraction_formula,dot_at_s,dot_at_t,dot_at_y]
    norm_num [sv,tv,yv,s,t] <;> ring <;> simp
  have h₂ : c 2 = (6/(q:ℂ))*(-1/(r:ℂ))*dT s t Y := by
    dsimp only [c]
    rw [contraction_formula,dot_at_s,dot_at_t,dot_at_y]
    have hs : sv 2=0 := rfl
    have ht : tv 2= -1/r := rfl
    have hy : yv 2=0 := rfl
    simp only [hs,ht,hy,Complex.ofReal_zero,Complex.ofReal_div,Complex.ofReal_neg,
      Complex.ofReal_one,zero_mul,zero_add,add_zero]
    change (6/(q:ℂ))*(-1/(r:ℂ)*dT s t Y) = _
    ring
  have hr : (r:ℂ)*c 2 = -(6/(q:ℂ))*dT s t Y := by
    rw [h₂]
    calc
      _ = -(6/(q:ℂ))*((r:ℂ)*dT s t Y/(r:ℂ)) := by ring
      _ = _ := by rw [mul_div_cancel_left₀ _ r_ne]
  fin_cases i
  · change (c 0+c 1-(r:ℂ)*w*c 2)/2 = (3/(q:ℂ))*(dS s t Y+w*dT s t Y)
    rw [show (r:ℂ)*w*c 2=w*((r:ℂ)*c 2) by ring,h₀,h₁,hr]
    ring
  · change (c 0-c 1)/2 = (3/(q:ℂ))*dY s t Y
    rw [h₀,h₁]
    ring
  · change (c 0+c 1-(r:ℂ)*wb*c 2)/2 = (3/(q:ℂ))*(dS s t Y+wb*dT s t Y)
    rw [show (r:ℂ)*wb*c 2=wb*((r:ℂ)*c 2) by ring,h₀,h₁,hr]
    ring

theorem half_pull_tensor (X Y Z : ℂ) (i : Fin 3) :
    pull (fun j => contraction ℂ tensor (lin X Y Z) j) i/2 =
      Complex.I*(cGrad X Y Z i-dGrad X Y Z i) := by
  rw [half_pull_tensor_raw]
  apply mul_left_cancel₀ q_ne
  have hm (z : ℂ) : (q:ℂ)*(3/(q:ℂ)*z) = (3:ℂ)*z := by
    calc
      _ = 3*((q:ℂ)*z/(q:ℂ)) := by ring
      _ = _ := by rw [mul_div_cancel_left₀ _ q_ne]
  calc
    _ = (3:ℂ)*(![dS (X+Z) (w*X+wb*Z) Y+w*dT (X+Z) (w*X+wb*Z) Y,
      dY (X+Z) (w*X+wb*Z) Y, dS (X+Z) (w*X+wb*Z) Y+wb*dT (X+Z) (w*X+wb*Z) Y] : V) i := by
        exact hm _
    _ = _ := by simpa only [eta,mul_assoc] using real_cubic_algebra X Y Z i

theorem pull_smul (l : ℂ) (x : V) (i : Fin 3) :
    pull (fun j => l*x j) i = l*pull x i := by
  fin_cases i <;> simp [pull] <;> ring

theorem eigen_pencil_iff (X Y Z l : ℂ) :
    EigenEq ℂ tensor (lin X Y Z) l ↔
      ∀ i, (Complex.I-l)*cGrad X Y Z i+(-Complex.I-l)*dGrad X Y Z i=0 := by
  constructor
  · intro h i
    have hfun : (fun j => contraction ℂ tensor (lin X Y Z) j) =
        fun j => l*squares (lin X Y Z) j := funext h
    have h' := half_pull_tensor X Y Z i
    rw [hfun,pull_smul,mul_div_assoc,half_pull_fermat] at h'
    linear_combination -h'
  · intro h
    have hfun : (fun j => contraction ℂ tensor (lin X Y Z) j) =
        fun j => l*squares (lin X Y Z) j := by
      apply pull_injective
      funext i
      rw [pull_smul]
      have h' := half_pull_tensor X Y Z i
      have h'' := half_pull_fermat X Y Z i
      linear_combination 2*h' - 2*l*h'' + 2*h i
    exact congrFun hfun

theorem fermat_no_nonzero (X Y Z : ℂ)
    (h : ∀ i, cGrad X Y Z i+dGrad X Y Z i=0) : X=0 ∧ Y=0 ∧ Z=0 := by
  have hf : squares (lin X Y Z)=0 := by
    apply pull_injective
    funext i
    have hz := half_pull_fermat X Y Z i
    rw [h i] at hz
    have h0 : pull 0 i = 0 := by fin_cases i <;> simp [pull]
    rw [h0]
    exact (div_eq_zero_iff.mp hz).resolve_right (by norm_num)
  apply lin_zero
  funext i
  exact pow_eq_zero (congrFun hf i)

noncomputable def diagFactors (t : ℂ) : V := ![t,1,t⁻¹]

theorem pull_scale_c (τ X Y Z : ℂ) (hτ : τ ≠ 0) (i : Fin 3) :
    diagFactors τ i*cGrad (τ*X) Y (τ⁻¹*Z) i=τ*cGrad X Y Z i := by
  fin_cases i <;> simp [diagFactors,cGrad] <;> field_simp [hτ] <;> simp [hτ] <;> ring

theorem pull_scale_d (τ X Y Z : ℂ) (hτ : τ ≠ 0) (i : Fin 3) :
    diagFactors τ i*dGrad (τ*X) Y (τ⁻¹*Z) i=τ⁻¹*dGrad X Y Z i := by
  fin_cases i <;> simp [diagFactors,dGrad] <;> field_simp [hτ] <;> simp [hτ] <;> ring

theorem pencil_nonzero (a b X Y Z : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ i, a*cGrad X Y Z i+b*dGrad X Y Z i=0) :
    X=0 ∧ Y=0 ∧ Z=0 := by
  obtain ⟨τ,hτ⟩ := IsAlgClosed.exists_pow_nat_eq (a/b) (by decide : 0 < (2 : ℕ))
  have hτ₀ : τ ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hτ
    exact (div_ne_zero ha hb) hτ.symm
  let μ := b*τ
  have hμ : μ ≠ 0 := mul_ne_zero hb hτ₀
  have hA : μ*τ=a := by
    dsimp [μ]
    rw [mul_assoc,← pow_two,hτ]
    field_simp [hb]
  have hB : μ*τ⁻¹=b := by simp [μ,mul_assoc,hτ₀]
  have hz : ∀ i, cGrad (τ*X) Y (τ⁻¹*Z) i+dGrad (τ*X) Y (τ⁻¹*Z) i=0 := by
    intro i
    have hd : diagFactors τ i ≠ 0 := by fin_cases i <;> simp [diagFactors,hτ₀]
    apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero hμ hd)
    rw [mul_assoc,mul_add,pull_scale_c _ _ _ _ hτ₀,pull_scale_d _ _ _ _ hτ₀,
      mul_add,← mul_assoc,← mul_assoc,hA,hB]
    exact h i
  obtain ⟨hX,hY,hZ⟩ := fermat_no_nonzero _ _ _ hz
  exact ⟨(mul_eq_zero.mp hX).resolve_left hτ₀,hY,
    (mul_eq_zero.mp hZ).resolve_left (inv_ne_zero hτ₀)⟩

#print axioms eigen_pencil_iff
#print axioms pencil_nonzero

end Qi.ComplexCubic
