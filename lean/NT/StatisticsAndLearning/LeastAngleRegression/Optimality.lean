import Mathlib.Tactic

namespace LastLasso

open Finset
open scoped BigOperators

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

def fit (X : I → J → ℝ) (b : I → ℝ) (j : J) : ℝ := ∑ i, X i j*b i

def residual (X : I → J → ℝ) (y : J → ℝ) (b : I → ℝ) (j : J) : ℝ := y j-fit X b j

def correlation (X : I → J → ℝ) (u : J → ℝ) (i : I) : ℝ := ∑ j, X i j*u j

def objective (X : I → J → ℝ) (y : J → ℝ) (lam : ℝ) (b : I → ℝ) : ℝ :=
  (1/2:ℝ)*(∑ j, (residual X y b j)^2)+lam*(∑ i, |b i|)

def KKTCoord (lam β r : ℝ) : Prop :=
  (0<β → r=lam) ∧ (β<0 → r= -lam) ∧ (β=0 → |r|≤lam)

def KKT (X : I → J → ℝ) (y : J → ℝ) (lam : ℝ) (b : I → ℝ) : Prop :=
  ∀ i, KKTCoord lam (b i) (correlation X (residual X y b) i)

theorem coord_penalty_bound {lam β r : ℝ} (hlam : 0≤lam) (h : KKTCoord lam β r) (u : ℝ) :
    r*u≤lam*(|β+u|-|β|) := by
  rcases lt_trichotomy β 0 with hn | hz | hp
  · rw [h.2.1 hn,abs_of_neg hn]
    have he : -(β+u)≤|β+u| := neg_le_abs _
    have hh := mul_le_mul_of_nonneg_left he hlam
    linarith only [hh]
  · rw [hz,zero_add,abs_zero,sub_zero]
    have hr : |r|≤lam := h.2.2 hz
    calc
      _ ≤ |r*u| := le_abs_self _
      _ = |r| * |u| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  · rw [h.1 hp,abs_of_pos hp]
    have he : β+u≤|β+u| := le_abs_self _
    have hh := mul_le_mul_of_nonneg_left he hlam
    linarith only [hh]

theorem cross_term (X : I → J → ℝ) (h : I → ℝ) (u : J → ℝ) :
    (∑ j, u j*fit X h j)=∑ i, (correlation X u i)*h i := by
  simp only [fit,correlation,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem residual_add (X : I → J → ℝ) (y : J → ℝ) (b h : I → ℝ) (j : J) :
    residual X y (b+h) j=residual X y b j-fit X h j := by
  simp [residual,fit,mul_add,Finset.sum_add_distrib]
  ring

theorem objective_gap_ge_sq (X : I → J → ℝ) (y : J → ℝ) (lam : ℝ) (b : I → ℝ)
    (hlam : 0≤lam) (hk : KKT X y lam b) (h : I → ℝ) :
    (1/2:ℝ)*(∑ j, (fit X h j)^2)≤objective X y lam (b+h)-objective X y lam b := by
  have hc : (∑ i, correlation X (residual X y b) i*h i)≤
      lam*((∑ i, |(b+h) i|)-(∑ i, |b i|)) := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => coord_penalty_bound hlam (hk i) (h i))
  have he : (∑ j, (residual X y (b+h) j)^2)=
      (∑ j, (residual X y b j)^2)-2*(∑ i, correlation X (residual X y b) i*h i)+
        ∑ j, (fit X h j)^2 := by
    simp_rw [residual_add,sub_sq]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← cross_term,Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold objective
  rw [he]
  linarith only [hc]

theorem kkt_is_minimizer (X : I → J → ℝ) (y : J → ℝ) (lam : ℝ) (b : I → ℝ)
    (hlam : 0≤lam) (hk : KKT X y lam b) (u : I → ℝ) :
    objective X y lam b≤objective X y lam u := by
  have h := objective_gap_ge_sq X y lam b hlam hk (u-b)
  rw [show b+(u-b)=u by abel] at h
  have hp : 0≤(1/2:ℝ)*∑ j, (fit X (u-b) j)^2 := by positivity
  linarith only [h,hp]

/-- The actual quadratic-plus-penalty minimizer. -/
def IsLassoFit (X : I → J → ℝ) (y : J → ℝ) (lam : ℝ) (b : I → ℝ) : Prop :=
  ∀ u, objective X y lam b≤objective X y lam u

theorem kkt_unique (X : I → J → ℝ) (y : J → ℝ) (lam : ℝ) (b : I → ℝ)
    (hX : Function.Injective (fit X)) (hlam : 0≤lam) (hk : KKT X y lam b)
    (u : I → ℝ) (hu : IsLassoFit X y lam u) : u=b := by
  have h := objective_gap_ge_sq X y lam b hlam hk (u-b)
  rw [show b+(u-b)=u by abel] at h
  have h0 := hu b
  have hs : (∑ j, (fit X (u-b) j)^2)≤0 := by linarith only [h,h0]
  have hh : fit X (u-b)=fit X 0 := by
    funext j
    have h1 : (fit X (u-b) j)^2≤∑ k, (fit X (u-b) k)^2 :=
      Finset.single_le_sum (f:=fun k => (fit X (u-b) k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : fit X (u-b) j=0 := by nlinarith only [h1,hs,sq_nonneg (fit X (u-b) j)]
    simpa [fit] using h2
  exact sub_eq_zero.mp (hX hh)

theorem residual_squares_le (X : I → J → ℝ) (y : J → ℝ) (lam : ℝ) (b : I → ℝ)
    (hlam : 0≤lam) (h : IsLassoFit X y lam b) :
    (∑ j, (residual X y b j)^2)≤∑ j, (y j)^2 := by
  have hh := h 0
  simp only [objective,residual,fit,Pi.zero_apply,mul_zero,Finset.sum_const_zero,sub_zero,
    abs_zero,add_zero] at hh
  have hp : 0≤lam*(∑ i, |b i|) := mul_nonneg hlam (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  unfold residual fit
  linarith only [hh,hp]

#print axioms kkt_unique
#print axioms residual_squares_le

#print axioms kkt_is_minimizer

end
end LastLasso
