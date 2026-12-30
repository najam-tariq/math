import NT.NetworkScience.DeletionOrdering.BernoulliCountMoments
import NT.NetworkScience.DeletionOrdering.InternalObservables

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section
namespace Retention

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma average_div_const (s : V→ℝ) (fixed : Finset V) (f : (V→Bool)→ℝ) (c : ℝ) :
    average s fixed (fun χ => f χ/c)=average s fixed f/c := by
  simpa only [div_eq_mul_inv] using average_mul_const s fixed f c⁻¹

lemma square_over_sub_fourth_bound (x t : ℝ) (ht : 0<t) :
    x^2/t-x^4/t^3 ≤ |x| := by
  let y := |x|/t
  have hy : 0 ≤ y := div_nonneg (abs_nonneg _) ht.le
  have hh : y^2-y^4 ≤ y := by
    by_cases h : y ≤ 1
    · have ht' := mul_le_mul_of_nonneg_left h hy
      nlinarith only [ht',pow_nonneg hy 4]
    · have hy₁ : 1 ≤ y := (lt_of_not_ge h).le
      have hy₂ : 1 ≤ y^2 := one_le_pow₀ hy₁
      have hb := mul_le_mul_of_nonneg_left hy₂ (sq_nonneg y)
      nlinarith only [hb,hy]
  have hmul := mul_le_mul_of_nonneg_right hh ht.le
  have he : (y^2-y^4)*t=x^2/t-x^4/t^3 := by
    unfold y
    rw [div_pow,div_pow,sq_abs,show |x|^4=x^4 from by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]]
    field_simp <;> ring
  rw [he,show y*t=|x| by exact div_mul_cancel₀ _ ht.ne'] at hmul
  exact hmul

lemma positive_part_tail_bound (x a : ℝ) (ha : 0<a) :
    max x 0 ≤ a*(if 0 ≤ x then (1:ℝ) else 0)+x^2/a := by
  by_cases hx : 0 ≤ x
  · rw [if_pos hx,max_eq_left hx,mul_one]
    by_cases hxa : x ≤ a
    · exact hxa.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) ha.le))
    · have h := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hxa)) hx
      have h' : x ≤ x^2/a := (le_div_iff₀ ha).2 (by nlinarith only [h])
      exact h'.trans (le_add_of_nonneg_left ha.le)
  · rw [if_neg hx,max_eq_right (lt_of_not_ge hx).le,mul_zero,zero_add]
    exact div_nonneg (sq_nonneg _) ha.le

/-- A centered statistic with variance v and fourth moment at most
4v² puts a uniform positive mass on each side of zero. This finite
bound avoids both a normal approximation and a change in the
retention probabilities. -/
theorem centered_tail_lower (s : V→ℝ) (X : (V→Bool)→ℝ) (v : ℝ)
    (hs₀ : ∀ w,0 ≤ s w) (hs₁ : ∀ w,s w ≤ 1)
    (hv : 0<v) (hmean : average s ∅ X=0)
    (hvar : average s ∅ (fun χ => X χ^2)=v)
    (hfour : average s ∅ (fun χ => X χ^4) ≤ 4*v^2) :
    (1:ℝ)/512 ≤ average s ∅ (fun χ => if 0 ≤ X χ then 1 else 0) := by
  let r := Real.sqrt v
  have hr : 0<r := Real.sqrt_pos.mpr hv
  have hr₂ : r^2=v := Real.sq_sqrt hv.le
  have hAbs : (3:ℝ)*r/16 ≤ average s ∅ (fun χ => |X χ|) := by
    have hT : 0<4*r := by positivity
    have hh := average_mono s ∅ hs₀ hs₁ (fun χ => square_over_sub_fourth_bound (X χ) (4*r) hT)
    rw [average_sub,average_div_const,average_div_const,hvar] at hh
    have hi := div_le_div_of_nonneg_right hfour (pow_nonneg hT.le 3)
    have he : v/(4*r)-4*v^2/(4*r)^3=3*r/16 := by
      rw [← hr₂]
      field_simp [hr.ne'] <;> ring
    linarith only [hh,hi,he]
  have hPart : (3:ℝ)*r/32 ≤ average s ∅ (fun χ => max (X χ) 0) := by
    have hp : 2*average s ∅ (fun χ => max (X χ) 0)=average s ∅ (fun χ => |X χ|) := by
      rw [← average_const_mul]
      have he : (fun χ => (2:ℝ)*max (X χ) 0)=(fun χ => X χ+|X χ|) := by
        funext χ
        by_cases h : 0 ≤ X χ
        · rw [max_eq_left h,abs_of_nonneg h]
          ring
        · rw [max_eq_right (lt_of_not_ge h).le,abs_of_neg (lt_of_not_ge h)]
          ring
      rw [he,average_add,hmean,zero_add]
    linarith only [hAbs,hp]
  have htail := average_mono s ∅ hs₀ hs₁ (fun χ => positive_part_tail_bound (X χ) (32*r) (by positivity))
  rw [average_add,average_const_mul,average_div_const,hvar] at htail
  have hRem : v/(32*r)=r/32 := by rw [← hr₂]; field_simp [hr.ne'] <;> ring
  rw [hRem] at htail
  by_contra! hn
  have hlt := mul_lt_mul_of_pos_left hn (show 0<32*r by positivity)
  linarith only [hPart,htail,hlt]

/-- For independent Bernoulli flags with variance at least one,
both weak tails around the mean have mass at least 1/512. -/
theorem centered_count_both_tails (s : V→ℝ) (T : Finset V)
    (hs₀ : ∀ w,0 ≤ s w) (hs₁ : ∀ w,s w ≤ 1) (hv : 1 ≤ countVar s T) :
    ((1:ℝ)/512 ≤ average s ∅ (fun χ => if 0 ≤ centeredSum s T χ then 1 else 0)) ∧
    ((1:ℝ)/512 ≤ average s ∅ (fun χ => if centeredSum s T χ ≤ 0 then 1 else 0)) := by
  let v := countVar s T
  have hv₀ : 0<v := lt_of_lt_of_le zero_lt_one hv
  have hf := centeredSum_fourth_bound s hs₀ hs₁ T
  have hf' : average s ∅ (fun χ => centeredSum s T χ^4) ≤ 4*v^2 := by
    have hh := mul_le_mul_of_nonneg_left hv hv₀.le
    change _ ≤ 3*v^2+v at hf
    nlinarith only [hf,hh]
  constructor
  · exact centered_tail_lower s (centeredSum s T) v hs₀ hs₁ hv₀
      (centeredSum_mean s T) (centeredSum_sq_mean s T) hf'
  · have hm : average s ∅ (fun χ => -centeredSum s T χ)=0 := by
      have hh := average_const_mul s ∅ (centeredSum s T) (-1:ℝ)
      simpa only [neg_one_mul,centeredSum_mean,mul_zero] using hh
    have h₂ : average s ∅ (fun χ => (-centeredSum s T χ)^2)=v := by
      simpa only [neg_sq] using centeredSum_sq_mean s T
    have h₄ : average s ∅ (fun χ => (-centeredSum s T χ)^4) ≤ 4*v^2 := by
      have he (x : ℝ) : (-x)^4=x^4 := by ring
      simpa only [he] using hf'
    simpa only [neg_nonneg] using centered_tail_lower s (fun χ => -centeredSum s T χ)
      v hs₀ hs₁ hv₀ hm h₂ h₄

lemma centered_count_eq (p : ℝ) (χ : V→Bool) :
    centeredSum (fun _ => p) Finset.univ χ = (SubsetSample.yesCount χ:ℝ)-(Fintype.card V:ℝ)*p := by
  unfold centeredSum centered bit SubsetSample.yesCount
  rw [Finset.sum_sub_distrib,Finset.sum_boole,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem both_size_tails (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k : ℕ)
    (hm : (k:ℝ)=(Fintype.card V:ℝ)*p)
    (hv : 1 ≤ (Fintype.card V:ℝ)*(p*(1-p))) :
    ((1:ℝ)/512 ≤ average (fun _ : V => p) ∅
      (fun χ => if k ≤ SubsetSample.yesCount χ then 1 else 0)) ∧
    ((1:ℝ)/512 ≤ average (fun _ : V => p) ∅
      (fun χ => if SubsetSample.yesCount χ ≤ k then 1 else 0)) := by
  have hvar : 1 ≤ countVar (fun _ : V => p) Finset.univ := by
    simpa only [countVar,siteVar,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hv
  have h := centered_count_both_tails (fun _ : V => p) Finset.univ (fun _ => hp₀) (fun _ => hp₁) hvar
  simpa only [centered_count_eq,← hm,sub_nonneg,sub_nonpos,Nat.cast_le] using h

#print axioms both_size_tails

end Retention
end
end Newman
