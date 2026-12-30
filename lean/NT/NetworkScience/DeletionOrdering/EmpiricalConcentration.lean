import Mathlib

open Filter Finset
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section
namespace FiniteAverage

def mean {A : Type*} [Fintype A] (f : A→ℝ) : ℝ := (∑ x, f x)/Fintype.card A

variable {A B : Type*} [Fintype A] [Fintype B]

lemma mean_const [Nonempty A] (c : ℝ) : mean (fun _ : A => c)=c := by
  unfold mean
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

lemma mean_add (f g : A→ℝ) : mean (fun x => f x+g x)=mean f+mean g := by
  simp [mean,Finset.sum_add_distrib,add_div]

lemma mean_sub (f g : A→ℝ) : mean (fun x => f x-g x)=mean f-mean g := by
  simp [mean,Finset.sum_sub_distrib,sub_div]

lemma mean_const_mul (f : A→ℝ) (c : ℝ) : mean (fun x => c*f x)=c*mean f := by
  rw [mean,mean,← Finset.mul_sum,mul_div_assoc]

lemma mean_mul_const (f : A→ℝ) (c : ℝ) : mean (fun x => f x*c)=mean f*c := by
  rw [mean,mean,← Finset.sum_mul,mul_div_right_comm]

lemma mean_div_const (f : A→ℝ) (c : ℝ) : mean (fun x => f x/c)=mean f/c := by
  simpa only [div_eq_mul_inv] using mean_mul_const f c⁻¹

lemma mean_le (f g : A→ℝ) (h : ∀ a, f a ≤ g a) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

lemma mean_swap (f : A→B→ℝ) :
    mean (fun a => mean (fun b => f a b))=mean (fun b => mean (fun a => f a b)) := by
  unfold mean
  simp only [← Finset.sum_div,div_div]
  rw [Finset.sum_comm,mul_comm]

lemma mean_product (f : A→ℝ) (g : B→ℝ) :
    mean (fun a => mean (fun b => f a*g b))=mean f*mean g := by
  simp only [mean_const_mul,mean_mul_const]

lemma mean_delta (a : A) : mean (fun b : A => if a=b then 1 else 0) = 1/(Fintype.card A:ℝ) := by
  simp [mean,Finset.sum_ite_eq]

lemma mean_empirical_square (f : A→B→ℝ) :
    mean (fun a => (mean (f a))^2) =
      mean (fun v => mean (fun w => mean (fun a => f a v*f a w))) := by
  simp only [pow_two,← mean_product]
  rw [mean_swap]
  congr 1
  funext v
  exact mean_swap (fun a w => f a v*f a w)

lemma mean_squared_error [Nonempty A] (f : A→ℝ) (m : ℝ) :
    mean (fun a => (f a-m)^2) = mean (fun a => (f a)^2) - 2*m*mean f + m^2 := by
  have he : (fun a => (f a-m)^2) = (fun a => (f a)^2 - (2*m)*f a + m^2) := by
    funext a
    ring
  rw [he,mean_add,mean_sub,mean_const_mul,mean_const]

/-- For a bounded statistic with exchangeable first and pair means,
the squared error of the empirical average is bounded by the pair
mean plus the diagonal correction. -/
theorem empirical_error_bound [Nonempty A] [Nonempty B]
    (f : A→B→ℝ) (hf₀ : ∀ a v, 0 ≤ f a v) (hf₁ : ∀ a v, f a v ≤ 1)
    (p q m : ℝ) (hq : 0 ≤ q)
    (hp : ∀ v, mean (fun a => f a v)=p)
    (hpq : ∀ v w, v ≠ w → mean (fun a => f a v*f a w)=q) :
    mean (fun a => (mean (f a)-m)^2) ≤ q+1/(Fintype.card B:ℝ)-2*m*p+m^2 := by
  have hf : mean (fun a => mean (f a))=p := by
    rw [mean_swap]
    simp only [hp,mean_const]
  have hprod (v w : B) : mean (fun a => f a v*f a w) ≤ q+(if v=w then 1 else 0) := by
    by_cases he : v=w
    · subst w
      simp only [if_true]
      calc
        _ ≤ mean (fun _ : A => 1) := mean_le _ _ (fun a => by
          have hh := mul_le_mul (hf₁ a v) (hf₁ a v) (hf₀ a v) (by norm_num : 0 ≤ (1:ℝ))
          simpa only [one_mul] using hh)
        _ ≤ _ := by rw [mean_const]; linarith
    · simp [if_neg he,add_zero,hpq v w he]
  rw [mean_squared_error,hf,mean_empirical_square]
  have hh : mean (fun v => mean (fun w => mean (fun a => f a v*f a w))) ≤ q+1/(Fintype.card B:ℝ) := by
    calc
      _ ≤ mean (fun v => mean (fun w => q+(if v=w then 1 else 0))) :=
        mean_le _ _ (fun v => mean_le _ _ (hprod v))
      _ = _ := by simp only [mean_add,mean_delta,mean_const]
  linarith only [hh]

theorem empirical_error_tendsto
    {Ω V : ℕ→Type*} [∀ n, Fintype (Ω n)] [∀ n, Fintype (V n)]
    [∀ n, Nonempty (Ω n)] [∀ n, Nonempty (V n)]
    (f : ∀ n, Ω n→V n→ℝ) (hf₀ : ∀ n a v, 0 ≤ f n a v) (hf₁ : ∀ n a v, f n a v ≤ 1)
    (p q : ℕ→ℝ) (m : ℝ) (hq : ∀ n, 0 ≤ q n)
    (hp : ∀ n v, mean (fun a => f n a v)=p n)
    (hpq : ∀ n v w, v ≠ w → mean (fun a => f n a v*f n a w)=q n)
    (hV : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop)
    (h₁ : Tendsto p atTop (𝓝 m)) (h₂ : Tendsto q atTop (𝓝 (m^2))) :
    Tendsto (fun n => mean (fun a => (mean (f n a)-m)^2)) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => 1/(Fintype.card (V n):ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero.comp hV)
  have hlim := ((h₂.add hi).sub (h₁.const_mul (2*m))).add (tendsto_const_nhds (x := m^2))
  have he : m^2+0-2*m*m+m^2=0 := by ring
  rw [he] at hlim
  exact squeeze_zero (fun n => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    (fun n => empirical_error_bound (f n) (hf₀ n) (hf₁ n) _ _ m (hq n) (hp n) (hpq n)) hlim

/-- Finite Chebyshev in the form used for the empirical degree law. -/
theorem empirical_probability_tendsto
    {Ω V : ℕ→Type*} [∀ n, Fintype (Ω n)] [∀ n, Fintype (V n)]
    (f : ∀ n, Ω n→V n→ℝ) (m : ℝ)
    (h : Tendsto (fun n => mean (fun a => (mean (f n a)-m)^2)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n => mean (fun a => if ε ≤ |mean (f n a)-m| then 1 else 0)) atTop (𝓝 0) := by
  have hε' : 0<ε^2 := pow_pos hε _
  apply squeeze_zero (fun n => div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    (Nat.cast_nonneg _)) _ (by simpa using h.div_const (ε^2))
  intro n
  rw [← mean_div_const]
  apply mean_le
  intro a
  split_ifs with h
  · apply (le_div_iff₀ hε').2
    rw [one_mul]
    have hh := pow_le_pow_left₀ hε.le h 2
    simpa only [sq_abs] using hh
  · exact div_nonneg (sq_nonneg _) hε'.le

#print axioms empirical_probability_tendsto
#print axioms empirical_error_tendsto

end FiniteAverage
end
end Newman
