import NT.MultilinearAlgebra.ComplexEigenvectors.Statement

open Finset
open scoped BigOperators

namespace Qi.ComplexCubic

abbrev V := Fin 3 → ℂ

noncomputable def r : ℝ := Real.rpow 2 (1/3)
noncomputable def q : ℝ := Real.sqrt 3

theorem r_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
theorem q_pos : 0 < q := Real.sqrt_pos.2 (by norm_num)

theorem r_cube : r^3 = 2 := by
  change (((2:ℝ)^(1/3:ℝ))^3) = 2
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2) (1/3) 3]
  norm_num

theorem q_sq : q^2=3 := Real.sq_sqrt (by norm_num)

noncomputable def eta : ℂ := (q:ℂ)*Complex.I
noncomputable def w : ℂ := (eta-1)/2
noncomputable def wb : ℂ := (-eta-1)/2

theorem q_sqC : (q:ℂ)^2=3 := by exact_mod_cast q_sq
theorem r_cubeC : (r:ℂ)^3=2 := by exact_mod_cast r_cube

theorem eta_sq : eta^2 = -3 := by
  rw [eta,mul_pow,q_sqC,Complex.I_sq]
  norm_num

theorem eta_ne : eta ≠ 0 := mul_ne_zero (by exact_mod_cast q_pos.ne') Complex.I_ne_zero
theorem q_ne : (q:ℂ) ≠ 0 := by exact_mod_cast q_pos.ne'
theorem r_ne : (r:ℂ) ≠ 0 := by exact_mod_cast r_pos.ne'

theorem w_sub_wb : w-wb=eta := by unfold w wb; ring
theorem w_ne_wb : w ≠ wb := by
  intro h
  apply eta_ne
  rw [← w_sub_wb,h,sub_self]

theorem wb_eq_w_sq : wb = w^2 := by
  unfold wb w
  linear_combination (-1/4 : ℂ)*eta_sq

theorem gamma_ne : 1-w ≠ 0 := by
  intro h
  have he : eta=3 := by unfold w at h; linear_combination -2*h
  have hh := eta_sq
  rw [he] at hh
  norm_num at hh

theorem gammab_ne : 1-wb ≠ 0 := by
  intro h
  have he : eta= -3 := by unfold wb at h; linear_combination 2*h
  have hh := eta_sq
  rw [he] at hh
  norm_num at hh

noncomputable def lin (X Y Z : ℂ) : V :=
  ![X+Z+Y,X+Z-Y,-(r:ℂ)*(w*X+wb*Z)]

noncomputable def pull (x : V) : V :=
  ![x 0+x 1-(r:ℂ)*w*x 2, x 0-x 1, x 0+x 1-(r:ℂ)*wb*x 2]

theorem lin_exists (x : V) : ∃ X Y Z : ℂ, lin X Y Z=x := by
  let S := (x 0+x 1)/2
  let T := -x 2/(r:ℂ)
  let X := (T-wb*S)/(w-wb)
  let Y := (x 0-x 1)/2
  let Z := S-X
  have hden : w-wb ≠ 0 := sub_ne_zero.mpr w_ne_wb
  have hT : w*X+wb*Z=T := by
    dsimp only [Z,X]
    field_simp [hden]
    ring
  refine ⟨X,Y,Z,?_⟩
  funext j
  fin_cases j
  · change X+(S-X)+Y=x 0
    dsimp [S,Y]
    ring
  · change X+(S-X)-Y=x 1
    dsimp [S,Y]
    ring
  · change -(r:ℂ)*(w*X+wb*Z)=x 2
    rw [hT]
    dsimp [T]
    calc
      _ = ((r:ℂ)*x 2)/(r:ℂ) := by ring
      _ = _ := mul_div_cancel_left₀ _ r_ne

theorem pull_injective : Function.Injective pull := by
  intro x y h
  have h₀ : x 0+x 1-(r:ℂ)*w*x 2 = y 0+y 1-(r:ℂ)*w*y 2 :=
    congrFun h 0
  have h₁ : x 0-x 1=y 0-y 1 := congrFun h 1
  have h₂ : x 0+x 1-(r:ℂ)*wb*x 2 = y 0+y 1-(r:ℂ)*wb*y 2 :=
    congrFun h 2
  have he : (r:ℂ)*(w-wb)*(x 2-y 2)=0 := by linear_combination h₂-h₀
  have hden : ((r:ℂ)*(w-wb)) ≠ 0 := mul_ne_zero r_ne (sub_ne_zero.mpr w_ne_wb)
  have h2 : x 2=y 2 := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hden)
  rw [h2] at h₀
  funext i
  fin_cases i
  · change x 0=y 0
    linear_combination 1/2*h₀+1/2*h₁
  · change x 1=y 1
    linear_combination 1/2*h₀-1/2*h₁
  · exact h2

theorem lin_zero {X Y Z : ℂ} (h : lin X Y Z=0) : X=0 ∧ Y=0 ∧ Z=0 := by
  have h₀ : X+Z+Y=0 := congrFun h 0
  have h₁ : X+Z-Y=0 := congrFun h 1
  have h₂ : -(r:ℂ)*(w*X+wb*Z)=0 := congrFun h 2
  have hS : X+Z=0 := by linear_combination 1/2*h₀+1/2*h₁
  have hT := (mul_eq_zero.mp h₂).resolve_left (neg_ne_zero.mpr r_ne)
  have hX : (w-wb)*X=0 := by linear_combination hT-wb*hS
  have hX0 := (mul_eq_zero.mp hX).resolve_left (sub_ne_zero.mpr w_ne_wb)
  exact ⟨hX0,by linear_combination (h₀-h₁)/2,by linear_combination hS-hX0⟩

noncomputable def dotR (v : Fin 3 → ℝ) (x : V) : ℂ := ∑ i, (v i:ℂ)*x i

noncomputable def sv : Fin 3 → ℝ := ![1/2,1/2,0]
noncomputable def tv : Fin 3 → ℝ := ![0,0,-1/r]
noncomputable def yv : Fin 3 → ℝ := ![1/2,-1/2,0]

noncomputable def symSq (a b : Fin 3 → ℝ) (j : Fin 3 → Fin 3) : ℝ :=
  (a (j 0)*a (j 1)*b (j 2)+a (j 0)*b (j 1)*a (j 2)+b (j 0)*a (j 1)*a (j 2))/3

def cube (a : Fin 3 → ℝ) (j : Fin 3 → Fin 3) : ℝ := a (j 0)*a (j 1)*a (j 2)

/-- The coefficient tensor of the archived real cubic, written as symmetric
products of its three real linear forms s,t,Y. -/
noncomputable def tensor : RealTensor 3 3 := fun j =>
  (6/q)*(cube sv j+2*symSq sv tv j+2*symSq tv sv j+cube tv j+
    symSq yv sv j+2*symSq yv tv j)

private theorem permutations_three : ∀ p : Equiv.Perm (Fin 3),
    (p 0=0 ∧ p 1=1 ∧ p 2=2) ∨ (p 0=0 ∧ p 1=2 ∧ p 2=1) ∨
    (p 0=1 ∧ p 1=0 ∧ p 2=2) ∨ (p 0=1 ∧ p 1=2 ∧ p 2=0) ∨
    (p 0=2 ∧ p 1=0 ∧ p 2=1) ∨ (p 0=2 ∧ p 1=1 ∧ p 2=0) := by decide

theorem tensor_symmetric : Supersymmetric tensor := by
  intro p j
  rcases permutations_three p with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;>
    simp only [tensor,cube,symSq,Function.comp_apply,a,b,c] <;> ring

private def pairIndices : Fin 3 × Fin 3 ≃ (Fin 2 → Fin 3) where
  toFun j := ![j.1,j.2]
  invFun j := (j 0,j 1)
  left_inv j := by cases j; rfl
  right_inv j := by funext i; fin_cases i <;> rfl

theorem contraction_cubic (A : RealTensor 3 3) (x : V) (i : Fin 3) :
    contraction ℂ A x i = ∑ j : Fin 3, ∑ k : Fin 3, (A ![i,j,k]:ℂ)*x j*x k := by
  unfold contraction
  rw [← Fintype.sum_equiv pairIndices (fun j => (A ![i,j.1,j.2]:ℂ)*x j.1*x j.2) _
    (fun j => by
      simp only [Fin.prod_univ_two]
      have he : Fin.cons i (pairIndices j) = ![i,j.1,j.2] := by funext t; fin_cases t <;> rfl
      rw [he]
      change (A ![i,j.1,j.2]:ℂ)*x j.1*x j.2 = (A ![i,j.1,j.2]:ℂ)*(x j.1*x j.2)
      ring)]
  rw [Fintype.sum_prod_type]

noncomputable def dS (s t y : ℂ) : ℂ := s^2+(4/3)*s*t+(2/3)*t^2+y^2/3
noncomputable def dT (s t y : ℂ) : ℂ := (2/3)*s^2+(4/3)*s*t+t^2+2*y^2/3
noncomputable def dY (s t y : ℂ) : ℂ := (2/3)*s*y+(4/3)*t*y

private theorem contraction_formula_aux (s t y : Fin 3 → ℝ) (a : ℝ) (x : V) (i : Fin 3) :
    contraction ℂ (fun j => a*(cube s j+2*symSq s t j+2*symSq t s j+cube t j+
      symSq y s j+2*symSq y t j)) x i =
    (a:ℂ)*((s i:ℂ)*dS (dotR s x) (dotR t x) (dotR y x)+
      (t i:ℂ)*dT (dotR s x) (dotR t x) (dotR y x)+
      (y i:ℂ)*dY (dotR s x) (dotR t x) (dotR y x)) := by
  rw [contraction_cubic]
  simp [cube,symSq,Fin.sum_univ_three,dotR,dS,dT,dY]
  push_cast
  ring

theorem contraction_formula (x : V) (i : Fin 3) :
    contraction ℂ tensor x i =
    (6/(q:ℂ))*((sv i:ℂ)*dS (dotR sv x) (dotR tv x) (dotR yv x)+
      (tv i:ℂ)*dT (dotR sv x) (dotR tv x) (dotR yv x)+
      (yv i:ℂ)*dY (dotR sv x) (dotR tv x) (dotR yv x)) := by
  unfold tensor
  rw [contraction_formula_aux]
  push_cast
  rfl

theorem dot_at_s (X Y Z : ℂ) : dotR sv (lin X Y Z)=X+Z := by
  simp [dotR,sv,lin,Fin.sum_univ_three]
  ring

theorem dot_at_t (X Y Z : ℂ) : dotR tv (lin X Y Z)=w*X+wb*Z := by
  simp [dotR,tv,lin,Fin.sum_univ_three]
  calc
    _ = (r:ℂ)*(w*X+wb*Z)/(r:ℂ) := by ring
    _ = _ := mul_div_cancel_left₀ _ r_ne

theorem dot_at_y (X Y Z : ℂ) : dotR yv (lin X Y Z)=Y := by
  simp [dotR,yv,lin,Fin.sum_univ_three]
  ring

#print axioms contraction_formula

end Qi.ComplexCubic
