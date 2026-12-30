module

public import Witness.BinaryMassSieve

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Real Finset
open scoped BigOperators MatrixGroups
namespace HS.AlmostSimple.BinaryMass
noncomputable section

def pool (s : ℕ) := (range 1024).filter (fun p => keep s p)

theorem in_pool {p s : ℕ} (hp : p.Prime) (hl : p<1024) (hd : p ∣ s) : p ∈ pool s := by
  refine mem_filter.mpr ⟨mem_range.mpr hl,?_⟩
  by_cases h : p ≤ 32
  · simp [keep,hp.two_le,hd,h,hp]
  · have he : p.gcd (Nat.factorial 32) = 1 := hp.coprime_factorial_of_lt (by omega)
    simp [keep,hp.two_le,hd,h,he]

theorem pool_ge {p s : ℕ} (hp : p ∈ pool s) : 2≤p := by
  have h := (mem_filter.mp hp).2
  simp only [keep,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1

theorem block_eq (f : ℕ → ℕ) (k a : ℕ) :
    block f k a = ∏ i ∈ range (2^k), f (a+i) := by
  induction k generalizing a with
  | zero => simp [block]
  | succ k ih =>
    rw [block,ih,ih,pow_succ,mul_two,prod_range_add]
    simp only [add_assoc]

theorem check_eq (s : ℕ) (f : ℕ → ℕ) :
    block (masked s f) 10 0 = ∏ p∈pool s, f p := by
  rw [block_eq,pool,prod_filter]
  simp only [zero_add,masked,show (2:ℕ)^10=1024 by decide]

theorem num_gt {p : ℕ} (hp : 2≤p) : 100 < num p := by
  change 101 ≤ Nat.sqrt (10000*p)
  rw [Nat.le_sqrt]
  omega

theorem upper_factor {p : ℕ} (hp : 2≤p) : factor p ≤ (num p:ℝ)/den p := by
  have hd : 0 < (den p:ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (num_gt hp)
  have hsq : (num p:ℝ)^2 ≤ 10000*p := by
    exact_mod_cast (show (num p)^2 ≤ 10000*p from Nat.le_sqrt'.mp le_rfl)
  have hu : (num p:ℝ) ≤ 100 * √(p:ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) p), Real.sqrt_nonneg (p:ℝ)]
  refine (div_le_div_iff₀ (sub_pos.mpr (root_gt hp)) hd).mpr ?_
  rw [den,Nat.cast_sub (num_gt hp).le,Nat.cast_ofNat]
  linarith

theorem pool_bound (s e : ℕ) (h : Check s e) (t : Finset ℕ) (hs : t ⊆ pool s) :
    (∏ p∈t, factor p) ≤ (2:ℝ)^e := by
  have h1 (p) (hp : p∈pool s) := one_le_factor (pool_ge hp)
  refine (prod_le_prod_of_subset_of_one_le₀ hs (fun p hp => zero_le_one.trans (h1 p (hs hp)))
    (fun p hp _ => h1 p hp)).trans ?_
  refine (prod_le_prod₀ (fun p hp => zero_le_one.trans (h1 p hp))
    (fun p hp => upper_factor (pool_ge hp))).trans ?_
  rw [Finset.prod_div_distrib]
  have hd' : 0 < ∏ p ∈ pool s, (den p:ℝ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (show 0 < den p from Nat.sub_pos_of_lt (num_gt (pool_ge hp)))
  apply (div_le_iff₀ hd').mpr
  unfold Check at h
  rw [check_eq,check_eq] at h
  exact_mod_cast h

theorem small_bound (n s e : ℕ) (h : Check s e) (hd : 2*oddPart n ∣ s) :
    (∏ p∈small n, factor p) ≤ (2:ℝ)^e := by
  have hs : small n ⊆ pool s := by
    intro p hp
    obtain ⟨hp,hl⟩ := mem_filter.mp hp
    refine in_pool (Nat.mem_primeFactors.mp hp).1 (by omega) (dvd_trans ?_ hd)
    rcases prime_cases hp with rfl|h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right h _
  exact pool_bound s e h _ hs

theorem small_general (r : ℕ) : (∏ p∈smallPrimes r, factor p) ≤ (2:ℝ)^21 := by
  apply pool_bound 0 21 unrestricted
  intro p hp
  obtain ⟨h,hl⟩ := mem_filter.mp hp
  exact in_pool (Nat.mem_primeFactors.mp h).1 (by omega) (dvd_zero _)

theorem small_le (n : ℕ) :
    (∏ p∈small n, factor p) ≤ (2:ℝ)^(if n≤64 then 12 else 21 : ℕ) := by
  split
  · rename_i hn
    exact small_bound n _ _ through64 (Nat.mul_dvd_mul_left 2 (oddPart_dvd hn))
  · exact small_bound n _ _ unrestricted (dvd_zero _)

#print axioms small_le

end
end HS.AlmostSimple.BinaryMass
