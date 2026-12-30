module

public import Witness.BinaryMassOrder

@[expose] public section

open Real Finset
open scoped BigOperators MatrixGroups
namespace HS.AlmostSimple.BinaryMass
noncomputable section

private theorem spacing (p : ℕ) (s : Finset ℕ)
    (hp : 1024 ≤ p ∧ p%2=1) (hs : ∀ x∈s, 1024 ≤ x ∧ x%2=1)
    (hlt : ∀ x∈s, x<p) : 1025+2*s.card ≤ p := by
  have hx : s.card ≤ (p-1025)/2 := by
    rw [←card_range ((p-1025)/2)]
    apply Finset.card_le_card_of_injOn (fun x => (x-1025)/2)
    · intro x h
      have := hs x h
      have := hlt x h
      exact mem_range.mpr (by dsimp only; omega)
    · intro x hx y hy he
      have := hs x hx
      have := hs y hy
      dsimp only at he
      omega
  omega

private theorem step (p k : ℕ) (hp : 1025+2*k ≤ p) :
    log (factor p) ≤ (25:ℝ)/24 *
      (√(1024+2*((k:ℝ)+1))-√(1024+2*(k:ℝ))) := by
  have hpr : (1025:ℝ)+2*k ≤ p := by exact_mod_cast hp
  let a := √(1024+2*((k:ℝ)+1))
  let b := √(1024+2*(k:ℝ))
  let z := √(p:ℝ)
  have ha : a^2 = 1024+2*((k:ℝ)+1) := Real.sq_sqrt (by positivity)
  have hb : b^2 = 1024+2*(k:ℝ) := Real.sq_sqrt (by positivity)
  have hz : z^2 = p := Real.sq_sqrt (by positivity)
  have hz0 : 0 ≤ z := sqrt_nonneg _
  have hz1 : 32 ≤ z := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have hab : a+b ≤ 2*z := by
    nlinarith [sq_nonneg (a-b)]
  have hs : 0 < a+b := by unfold a b; positivity
  have he : (a-b)*(a+b)=2 := by nlinarith
  have hd : 0 < z-1 := by linarith
  have hh := log_le_sub_one_of_pos (div_pos (by linarith : 0<z) hd)
  refine hh.trans ?_
  change z/(z-1)-1 ≤ (25:ℝ)/24*(a-b)
  rw [div_sub_one hd.ne',sub_sub_cancel,div_le_iff₀ hd]
  apply le_of_mul_le_mul_right _ hs
  rw [show 25/24*(a-b)*(z-1)*(a+b)=(25:ℝ)/24*((a-b)*(a+b))*(z-1) by ring,he]
  linarith

theorem large_log (s : Finset ℕ) (hs : ∀ p∈s, 1024 ≤ p ∧ p%2=1) :
    log (∏ p∈s, factor p) ≤ (25:ℝ)/24 * (√(1024+2*(s.card:ℝ))-32) := by
  rw [Real.log_prod (fun p h => (zero_lt_one.trans_le (one_le_factor
    (show 2≤p from (by decide : 2≤1024).trans (hs p h).1))).ne')]
  induction s using Finset.induction_on_max with
  | empty =>
    have hx : Real.sqrt 1024 = 32 := by
      rw [show (1024:ℝ)=32^2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [hx]
  | insert p s hlt ih =>
    have s' : ∀ x∈s, 1024 ≤ x ∧ x%2=1 := fun x h => hs x (mem_insert_of_mem h)
    have hp := hs p (mem_insert_self _ _)
    have h := step p s.card (spacing p s hp s' hlt)
    have hn : p∉s := fun h => (hlt p h).false
    rw [sum_insert hn,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    linarith [ih s']

theorem count_log (r n : ℕ) (hc : 20*(largePrimes r).card ≤ n*(n+1)) :
    log (∏ p ∈ largePrimes r, factor p) ≤ (25:ℝ)/24 * (√(1024+n*((n:ℝ)+1)/10)-32) := by
  refine (large_log (largePrimes r) (fun p hp => big_spec hp)).trans ?_
  have h : (20:ℝ)*(largePrimes r).card ≤ n*((n:ℝ)+1) := by exact_mod_cast hc
  exact mul_le_mul_of_nonneg_left (sub_le_sub (Real.sqrt_le_sqrt (by linarith)) le_rfl) (by norm_num)

theorem big_log (n : ℕ) :
    log (∏ p ∈ big n, factor p) ≤ (25:ℝ)/24 * (√(1024+n*((n:ℝ)+1)/10)-32) :=
  count_log _ _ (big_count n)

#print axioms big_log

end
end HS.AlmostSimple.BinaryMass
