import NT.NetworkScience.DeletionOrdering.RetentionFactorization

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section
namespace Retention

variable {V : Type*} [Fintype V] [DecidableEq V]

def centered (s : V→ℝ) (χ : V→Bool) (v : V) : ℝ := bit χ v-s v

def centeredSum (s : V→ℝ) (T : Finset V) (χ : V→Bool) : ℝ :=
  ∑ v ∈ T, centered s χ v

def siteVar (s : V→ℝ) (v : V) : ℝ := s v*(1-s v)

def countVar (s : V→ℝ) (T : Finset V) : ℝ := ∑ v ∈ T, siteVar s v

lemma centered_mean (s : V→ℝ) (v : V) : average s ∅ (fun χ => centered s χ v)=0 := by
  unfold centered
  rw [average_sub,average_fresh_bit s ∅ v (Finset.notMem_empty v),average_const,sub_self]

lemma centeredSum_mean (s : V→ℝ) (T : Finset V) : average s ∅ (centeredSum s T)=0 := by
  unfold centeredSum
  rw [average_sum]
  simp only [centered_mean,Finset.sum_const_zero]

lemma centered_sq_mean (s : V→ℝ) (v : V) :
    average s ∅ (fun χ => centered s χ v^2)=siteVar s v := by
  simpa only [← pow_two,centered,siteVar,if_true] using average_centered_prod s v v

lemma centeredSum_sq_mean (s : V→ℝ) (T : Finset V) :
    average s ∅ (fun χ => centeredSum s T χ^2)=countVar s T := by
  classical
  have h := weighted_centered_square s (fun v => if v ∈ T then 1 else 0)
  have hL (χ : V→Bool) : (∑ v : V, (if v∈T then (1:ℝ) else 0)*(bit χ v-s v)) =
      centeredSum s T χ := by
    simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,centeredSum,centered]
  have hR (v : V) : (if v∈T then (1:ℝ) else 0)^2*s v*(1-s v) =
      if v∈T then siteVar s v else 0 := by split_ifs <;> simp [siteVar]
  simp_rw [hL,hR,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at h
  exact h

lemma centeredSq_nonneg (s : V→ℝ) (v : V) (hs₀ : 0 ≤ s v) (hs₁ : s v ≤ 1) (χ : V→Bool) :
    centered s χ v^4 ≤ centered s χ v^2 := by
  have hn : |centered s χ v| ≤ 1 := by
    unfold centered bit
    split_ifs <;> (apply abs_le.mpr; constructor <;> linarith)
  have hq : centered s χ v^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hn 2
    simpa only [sq_abs,one_pow] using h
  nlinarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg (centered s χ v))]

lemma mixed_powers (s : V→ℝ) (T : Finset V) (v : V) (hv : v ∉ T) (k r : ℕ) :
    average s ∅ (fun χ => centeredSum s T χ^k * centered s χ v^r) =
      average s ∅ (fun χ => centeredSum s T χ^k) *
        average s ∅ (fun χ => centered s χ v^r) := by
  let g (b : Bool) := ((if b then (1:ℝ) else 0)-s v)^r
  have hindep (χ ψ : V→Bool) (h : ∀ u, u ≠ v → χ u=ψ u) :
      centeredSum s T χ^k=centeredSum s T ψ^k := by
    apply congrArg (fun x : ℝ => x^k)
    unfold centeredSum
    apply Finset.sum_congr rfl
    intro u hu
    have hne : u ≠ v := fun he => hv (he ▸ hu)
    simp only [centered,bit,h u hne]
  have h := average_factor_bit s v (fun χ => centeredSum s T χ^k) g hindep
  change _ = average s ∅ (fun χ => centeredSum s T χ^k) * average s ∅ (fun χ => g (χ v))
  rw [average_bit_test s v g]
  exact h

/-- Fourth central moment bound for counts of independent site flags.
The proof keeps the diagonal and pair contributions explicit. -/
theorem centeredSum_fourth_bound (s : V→ℝ) (hs₀ : ∀ v,0 ≤ s v) (hs₁ : ∀ v,s v ≤ 1)
    (T : Finset V) :
    average s ∅ (fun χ => centeredSum s T χ^4) ≤ 3*countVar s T^2+countVar s T := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [centeredSum,countVar,Finset.sum_empty,zero_pow (by decide : (4:ℕ) ≠ 0),
      zero_pow (by decide : (2:ℕ) ≠ 0),average_const,mul_zero,add_zero,le_refl]
  | @insert v T hv ih =>
    have hfour : average s ∅ (fun χ => centered s χ v^4) ≤ siteVar s v := by
      rw [← centered_sq_mean s v]
      exact average_mono s ∅ hs₀ hs₁ (centeredSq_nonneg s v (hs₀ v) (hs₁ v))
    have he : (fun χ => centeredSum s (insert v T) χ^4) =
        (fun χ => centeredSum s T χ^4 +
          4*(centeredSum s T χ^3*centered s χ v^1) +
          6*(centeredSum s T χ^2*centered s χ v^2) +
          4*(centeredSum s T χ^1*centered s χ v^3) +
          centered s χ v^4) := by
      funext χ
      simp only [centeredSum,Finset.sum_insert hv]
      ring
    rw [he]
    simp only [average_add,average_const_mul]
    rw [mixed_powers s T v hv 3 1,mixed_powers s T v hv 2 2,mixed_powers s T v hv 1 3]
    simp only [pow_one,centered_mean,centeredSum_mean,centered_sq_mean,centeredSum_sq_mean,
      mul_zero,zero_mul,add_zero,countVar,Finset.sum_insert hv] at *
    nlinarith only [ih,hfour,sq_nonneg (siteVar s v)]

#print axioms centeredSum_fourth_bound

end Retention
end
end Newman
