import Mathlib

open Set Filter
open scoped BigOperators

namespace FOY
noncomputable section
open Real

/-- The distribution on positive-mass grid cells conditional on one
stopping cylinder. These bounds are imposed separately on each
cylinder before making any rare-event comparison. -/
structure CellLaw (J : Type*) [Fintype J] (ε K₀ K₁ : ℝ) where
  eps_pos : 0 < ε
  maxMass : 1 ≤ K₀
  countBound : (Fintype.card J : ℝ) ≤ K₁/ε
  weight : J → ℝ
  weight_pos : ∀ j, 0 < weight j
  weight_le : ∀ j, weight j ≤ K₀*ε
  sum_weight : ∑ j, weight j=1

namespace CellLaw

variable {J : Type*} [Fintype J] {ε K₀ K₁ : ℝ} (Q : CellLaw J ε K₀ K₁)

def error (j : J) := -log (Q.weight j/ε)

theorem lower (j : J) : -log K₀≤Q.error j := by
  apply neg_le_neg
  exact log_le_log (div_pos (Q.weight_pos j) Q.eps_pos)
    ((div_le_iff₀ Q.eps_pos).mpr (Q.weight_le j))

theorem error_density (j : J) : Q.weight j=ε*exp (-(Q.error j)) := by
  rw [error,neg_neg,exp_log (div_pos (Q.weight_pos j) Q.eps_pos)]
  field_simp [Q.eps_pos.ne']

include Q in
theorem K₁_nonneg : 0≤K₁ := by
  have h : 0≤K₁/ε := (Nat.cast_nonneg _).trans Q.countBound
  simpa only [zero_mul] using (le_div_iff₀ Q.eps_pos).mp h

def cutoff {J : Type*} [Fintype J] {ε K₀ K₁ : ℝ} (_Q : CellLaw J ε K₀ K₁) :=
  log (2*K₁+1)

theorem cutoff_nonneg : 0≤Q.cutoff := log_nonneg (by linarith [Q.K₁_nonneg])

theorem tail_bound (L : ℝ) :
    (∑ j∈Finset.univ.filter (fun j => L<Q.error j), Q.weight j) ≤ K₁*exp (-L) := by
  let T := (Finset.univ : Finset J).filter (fun j => L<Q.error j)
  have hcard : (T.card:ℝ)≤K₁/ε := by
    apply le_trans _ Q.countBound
    exact_mod_cast Finset.card_filter_le _ _
  have hQ (j : J) (hj : j∈T) : Q.weight j≤ε*exp (-L) := by
    rw [Q.error_density]
    apply mul_le_mul_of_nonneg_left _ Q.eps_pos.le
    exact exp_le_exp.mpr (neg_le_neg ((Finset.mem_filter.mp hj).2.le))
  calc
    _ ≤ ∑ _j∈T, ε*exp (-L) := Finset.sum_le_sum hQ
    _ = (T.card:ℝ)*(ε*exp (-L)) := by simp [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (K₁/ε)*(ε*exp (-L)) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg Q.eps_pos.le (exp_pos _).le)
    _ = _ := by field_simp [Q.eps_pos.ne']

theorem good_cells :
    1/2≤∑ j∈Finset.univ.filter (fun j => Q.error j≤Q.cutoff), Q.weight j := by
  have h := Q.tail_bound Q.cutoff
  have hc : K₁*exp (-Q.cutoff)≤1/2 := by
    have hc₀ : 0<2*K₁+1 := by linarith [Q.K₁_nonneg]
    rw [cutoff,exp_neg,exp_log hc₀,← div_eq_mul_inv,div_le_iff₀ hc₀]
    linarith
  have hsum := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset J)) (p := fun j => Q.cutoff<Q.error j) (f := Q.weight)
  simp only [not_lt,Q.sum_weight] at hsum
  linarith only [hsum,h,hc]

theorem good_cells_in_bin :
    1/2≤∑ j∈Finset.univ.filter (fun j => Q.error j∈Icc (-log K₀) Q.cutoff), Q.weight j := by
  have h (j : J) : Q.error j∈Icc (-log K₀) Q.cutoff ↔ Q.error j≤Q.cutoff :=
    and_iff_right (Q.lower j)
  simpa only [h] using Q.good_cells

theorem error_sq_weight (j : J) : Q.weight j*(Q.error j)^2 ≤ Q.weight j*(log K₀)^2+2*ε := by
  by_cases h : 0≤Q.error j
  · have hE : (Q.error j)^2 ≤ 2*exp (Q.error j) := by
      linarith only [quadratic_le_exp_of_nonneg h,h]
    have hscale := mul_le_mul_of_nonneg_left hE (Q.weight_pos j).le
    have hm : Q.weight j*(2*exp (Q.error j))=2*ε := by
      rw [Q.error_density]
      calc
        _ = 2*ε*(exp (-Q.error j)*exp (Q.error j)) := by ring
        _ = _ := by rw [← exp_add,neg_add_cancel,exp_zero,mul_one]
    rw [hm] at hscale
    have hd : 0≤Q.weight j*(log K₀)^2 := mul_nonneg (Q.weight_pos j).le (sq_nonneg _)
    linarith only [hscale,hd]
  · have hE : |Q.error j|≤log K₀ := by
      rw [abs_of_neg (lt_of_not_ge h)]
      linarith only [Q.lower j]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hE 2
    rw [sq_abs] at hs
    have hm := mul_le_mul_of_nonneg_left hs (Q.weight_pos j).le
    linarith only [hm,Q.eps_pos]

theorem error_second_moment : ∑ j, Q.weight j*(Q.error j)^2 ≤ (log K₀)^2+2*K₁ := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset J)) (fun j _ => Q.error_sq_weight j)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,Q.sum_weight,one_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at h
  have h1 := (le_div_iff₀ Q.eps_pos).mp Q.countBound
  nlinarith only [h,h1]

theorem error_first_moment : ∑ j, Q.weight j*|Q.error j| ≤ 1+(log K₀)^2+2*K₁ := by
  have hf (j : J) : |Q.error j| ≤ 1+(Q.error j)^2 := by
    nlinarith only [sq_nonneg (|Q.error j|-1/2),sq_abs (Q.error j)]
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset J))
    (fun j _ => mul_le_mul_of_nonneg_left (hf j) (Q.weight_pos j).le)
  simp only [mul_add,mul_one,Finset.sum_add_distrib,Q.sum_weight] at hh
  linarith only [hh,Q.error_second_moment]

#print axioms good_cells_in_bin
#print axioms error_second_moment

end CellLaw
end
end FOY
