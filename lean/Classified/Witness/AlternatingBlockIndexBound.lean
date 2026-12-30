module

public import Witness.AlternatingBlockOrders
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

namespace HS.AlmostSimple

private abbrev cubicBlockBound (a b : ℕ) : Prop :=
  a.factorial ^ b * b.factorial * (a*b)^3 < 3*(a*b).factorial

theorem cube_succ_le_three (a : ℕ) (ha : 3 ≤ a) : (a+1)^3 ≤ 3*a^3 := by
  have h := Nat.pow_le_pow_left (show 3*(a+1) ≤ 4*a by omega) 3
  simp only [mul_pow] at h
  norm_num at h
  omega

private theorem cube_succ_le_four (b : ℕ) (hb : 2 ≤ b) : (b+1)^3 ≤ 4*b^3 := by
  have h := Nat.pow_le_pow_left (show 2*(b+1) ≤ 3*b by omega) 3
  simp only [mul_pow] at h
  norm_num at h
  omega

private theorem propagate_cubic_bound
    {D D' n n' d c : ℕ} (h : D*n^3 < 3*n.factorial) (hd : D' = D*d)
    (hdeg : n'^3 ≤ c*n^3) (hc : 0 < c*d)
    (hfac : n.factorial*(c*d) ≤ n'.factorial) : D'*n'^3 < 3*n'.factorial := by
  calc
    D'*n'^3 ≤ D'*(c*n^3) := Nat.mul_le_mul_left _ hdeg
    _ = (D*n^3)*(c*d) := by rw [hd]; ring
    _ < (3*n.factorial)*(c*d) := Nat.mul_lt_mul_of_pos_right h hc
    _ = 3*(n.factorial*(c*d)) := by ring
    _ ≤ 3*n'.factorial := Nat.mul_le_mul_left _ hfac

private theorem block_bound_step_size (a b : ℕ) (ha : 3 ≤ a) (hb : 2 ≤ b)
    (h : cubicBlockBound a b) : cubicBlockBound (a+1) b := by
  have hm : 2*a ≤ a*b := by simpa [mul_comm] using Nat.mul_le_mul_left a hb
  have hs' := Nat.pow_le_pow_left (show 7*(a+1) ≤ 4*(2*a+1) by omega) 2
  simp only [mul_pow] at hs'
  norm_num at hs'
  have hsq : 3*(a+1)^2 ≤ (2*a+1)^2 := by omega
  have hprod : 3*(a+1)^b ≤ (a*b+1).ascFactorial b := by
    obtain ⟨k,hk⟩ : ∃ k : ℕ, b = 2+k := ⟨b-2,by omega⟩
    calc
      3*(a+1)^b = (3*(a+1)^2)*(a+1)^k := by rw [hk,pow_add,mul_assoc]
      _ ≤ (a*b+1)^2*(a*b+1)^k :=
        Nat.mul_le_mul (hsq.trans (Nat.pow_le_pow_left (by omega) 2))
          (Nat.pow_le_pow_left (by omega) _)
      _ = (a*b+1)^b := by rw [hk,pow_add]
      _ ≤ _ := Nat.pow_succ_le_ascFactorial _ _
  apply propagate_cubic_bound (d := (a+1)^b) (c := 3) h
  · rw [Nat.factorial_succ,mul_pow]
    ring
  · rw [mul_pow,mul_pow,← mul_assoc]
    exact Nat.mul_le_mul_right _ (cube_succ_le_three a ha)
  · positivity
  · rw [show (a+1)*b = a*b+b by ring, ← Nat.factorial_mul_ascFactorial]
    exact Nat.mul_le_mul_left _ hprod

private theorem scaled_factorial_le_asc (t k : ℕ) (ht : 4 ≤ t) (hk : 0 < k) :
    4*k.factorial ≤ t.ascFactorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k = 0
    · subst k
      simpa [Nat.ascFactorial_succ] using ht
    rw [Nat.factorial_succ,Nat.ascFactorial_succ,← mul_assoc,mul_comm 4, mul_assoc]
    exact Nat.mul_le_mul (by omega) (ih (Nat.pos_of_ne_zero he))

private theorem block_bound_step_count (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : cubicBlockBound a b) : cubicBlockBound a (b+1) := by
  have hab : 4 ≤ a*b := (show 2*2 ≤ a*b from Nat.mul_le_mul ha hb)
  have hprod : 4*(a.factorial*(b+1)) ≤ (a*b+1).ascFactorial a := by
    obtain ⟨k,hk⟩ : ∃ k : ℕ, a = k+1 := ⟨a-1,by omega⟩
    rw [hk] at ha ⊢
    rw [Nat.ascFactorial_succ,Nat.factorial_succ]
    have he : (k+1)*b+1+k = (k+1)*(b+1) := by ring
    rw [he]
    calc
      4*((k+1)*k.factorial*(b+1)) = ((k+1)*(b+1))*(4*k.factorial) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (scaled_factorial_le_asc _ _ (by rw [← hk]; omega) (by omega))
  apply propagate_cubic_bound (d := a.factorial*(b+1)) (c := 4) h
  · rw [pow_succ, Nat.factorial_succ]
    ring
  · rw [mul_pow,mul_pow,← mul_assoc,mul_comm 4, mul_assoc]
    exact Nat.mul_le_mul_left _ (cube_succ_le_four b hb)
  · positivity
  · rw [show a*(b+1) = a*b+a by ring, ← Nat.factorial_mul_ascFactorial]
    exact Nat.mul_le_mul_left _ hprod

private theorem block_bound_grow_size {a a' b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b)
    (h : a ≤ a') (h₀ : cubicBlockBound a b) : cubicBlockBound a' b := by
  induction a', h using Nat.le_induction with
  | base => exact h₀
  | succ a' ha' ih => exact block_bound_step_size a' b (ha.trans ha') hb ih

private theorem block_bound_grow_count {a b b' : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : b ≤ b') (h₀ : cubicBlockBound a b) : cubicBlockBound a b' := by
  induction b', h using Nat.le_induction with
  | base => exact h₀
  | succ b' hb' ih => exact block_bound_step_count a b' ha (hb.trans hb') ih

/-- The wreath-product index is strictly greater than the cubic
cutoff in Garonzi–Margolis Lemma 3.1. The six base cases suffice
because the ratio to the cube of the degree grows in both variables. -/
theorem imprimitive_cubic_factorial_bound (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hn : 19 ≤ a*b) : a.factorial^b*b.factorial*(a*b)^3 < 3*(a*b).factorial := by
  change cubicBlockBound a b
  have grow {x y : ℕ} (hx : 3 ≤ x) (hy : 2 ≤ y) (hxa : x ≤ a) (hyb : y ≤ b)
      (hxy : cubicBlockBound x y) : cubicBlockBound a b :=
    block_bound_grow_count ha hy hyb (block_bound_grow_size hx hy hxa hxy)
  by_cases ha₂ : a = 2
  · subst a
    exact block_bound_grow_count (by decide) (by decide : 2 ≤ 10) (by omega)
      (show cubicBlockBound 2 10 from by decide +kernel)
  have ha₃ : 3 ≤ a := by omega
  by_cases hb₇ : 7 ≤ b
  · exact grow (by decide) (by decide) ha₃ hb₇
      (show cubicBlockBound 3 7 from by decide +kernel)
  interval_cases b
  · exact grow (by decide) (by decide) (by omega) (by decide)
      (show cubicBlockBound 10 2 from by decide +kernel)
  · exact grow (by decide) (by decide) (by omega) (by decide)
      (show cubicBlockBound 7 3 from by decide +kernel)
  · exact grow (by decide) (by decide) (by omega) (by decide)
      (show cubicBlockBound 5 4 from by decide +kernel)
  · exact grow (by decide) (by decide) (by omega) (by decide)
      (show cubicBlockBound 4 5 from by decide +kernel)
  · exact grow (by decide) (by decide) (by omega) (by decide)
      (show cubicBlockBound 4 5 from by decide +kernel)

open MulAction Equiv.Perm in
/-- For the actual action the imprimitive index exceeds the cutoff,
without assuming a subgroup table, Stirling, or a wreath formula. -/
theorem alternating_imprimitive_cubic_index {X : Type*}
    [Fintype X] [DecidableEq X] [Nontrivial X] (hX : 19 ≤ Nat.card X)
    (H : Subgroup (alternatingGroup X)) [IsPretransitive H X] (hi : ¬ IsPreprimitive H X) :
    (Nat.card X)^3 < 3*H.index := by
  obtain ⟨a,b,ha,hb,hab,hd⟩ := alternating_imprimitive_order_dvd H hi
  have hc := imprimitive_cubic_factorial_bound a b ha hb (hab.symm ▸ hX)
  rw [hab] at hc
  have haf : 2 ≤ a.factorial := Nat.factorial_le ha
  have hp : a.factorial ≤ a.factorial^b := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (Nat.factorial_pos a) (show 1 ≤ b by omega)
  have hprod : 2 ≤ a.factorial^b*b.factorial := by
    have h := Nat.mul_le_mul (haf.trans hp) (show 1 ≤ b.factorial from Nat.factorial_pos b)
    simpa only [mul_one] using h
  have hle := Nat.le_of_dvd (Nat.div_pos hprod (by decide : 0 < 2)) hd
  have h' : 2*Nat.card H ≤ a.factorial^b*b.factorial := by omega
  have hm : (3*H.index)*(2*Nat.card H) = 3*(Nat.card X).factorial := by
    calc
      _ = 3*(2*(H.index*Nat.card H)) := by ring
      _ = _ := by rw [H.index_mul_card, two_mul_nat_card_alternatingGroup, Nat.card_perm]
  by_contra! he
  have he' := Nat.mul_le_mul he h'
  rw [hm, mul_comm ((Nat.card X)^3)] at he'
  exact (Nat.not_lt_of_ge he') hc

#print axioms imprimitive_cubic_factorial_bound
#print axioms alternating_imprimitive_cubic_index

end HS.AlmostSimple
