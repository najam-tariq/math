import NT.GroupTheory.CosetPartitions.DivisorSupply

namespace HS.Packets

open scoped BigOperators

attribute [local irreducible] packetMass smallOdds

private def oddAt : ℕ ↪ ℕ :=
  ⟨fun j => 2*j+1, fun _ _ h => by change 2*_+1 = 2*_+1 at h; omega⟩

private theorem smallOdds_even (n : ℕ) :
    smallOdds (2*n) = (Finset.range n).map oddAt := by
  ext k
  constructor
  · intro hk
    rw [smallOdds] at hk
    obtain ⟨hI, hm⟩ := Finset.mem_filter.mp hk
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hI
    apply Finset.mem_map.mpr
    refine ⟨k/2, Finset.mem_range.mpr (by omega), ?_⟩
    change 2*(k/2)+1 = k
    omega
  · intro hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
    have ht := Finset.mem_range.mp hj
    rw [smallOdds, Finset.mem_filter]
    change (2*j+1) ∈ Finset.Icc 1 (2*n) ∧ (2*j+1)%2 = 1
    exact ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩

private def prefixUpper (j : ℕ) : ℕ := (100000000000 + 2*j) / (2*j+1)

private theorem prefixUpper_eval :
    (∑ j ∈ Finset.range 128, prefixUpper j) = 340777141718 := by decide +kernel

private theorem prefix_le (j : ℕ) :
    (2*(j : ℝ)+1)⁻¹ ≤ (prefixUpper j : ℝ) / 100000000000 := by
  have hm := Nat.div_add_mod (100000000000+2*j) (2*j+1)
  have hr := Nat.mod_lt (100000000000+2*j) (show 0 < 2*j+1 by omega)
  change (2*j+1)*prefixUpper j + (100000000000+2*j)%(2*j+1) = _ at hm
  have hh : 100000000000 ≤ (2*j+1)*prefixUpper j := by omega
  have hh' : (100000000000 : ℝ) ≤ (2*(j : ℝ)+1)*(prefixUpper j : ℝ) := by exact_mod_cast hh
  have hj : (0:ℝ) < 2*(j:ℝ)+1 := by positivity
  rw [← one_div, div_le_div_iff₀ hj (by norm_num : (0:ℝ) < 100000000000)]
  simpa only [one_mul, mul_comm] using hh'

private noncomputable def oddLog (j : ℕ) : ℝ := Real.log (2*(j:ℝ)+1)

private theorem odd_step_le (j : ℕ) :
    (2*((j+1 : ℕ) : ℝ)+1)⁻¹ ≤ (oddLog (j+1)-oddLog j)/2 := by
  let x := 2*((j+1 : ℕ) : ℝ)+1
  let y := 2*(j:ℝ)+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have he : y/x - 1 = -2*x⁻¹ := by
    field_simp
    simp [x,y]
    ring
  rw [he] at h
  change x⁻¹ ≤ (Real.log x - Real.log y)/2
  linarith only [h]

private theorem odd_tail_le (a n : ℕ) :
    (∑ j ∈ Finset.range n, (2*((a+j+1 : ℕ) : ℝ)+1)⁻¹) ≤
      (oddLog (a+n)-oddLog a)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hl := odd_step_le (a+n)
    rw [← Nat.add_assoc a n 1]
    linarith only [ih,hl]

@[irreducible] private noncomputable def oddSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (2*(j:ℝ)+1)⁻¹

private theorem cast_small_odd_mass (n : ℕ) :
    ((packetMass (smallOdds (2*n)) : ℚ) : ℝ) = oddSum n := by
  rw [smallOdds_even, packetMass, Finset.sum_map, oddSum]
  simp only [Rat.cast_sum,Rat.cast_inv,oddAt,Function.Embedding.coeFn_mk,
    Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]

private theorem oddSum_add (a b : ℕ) :
    oddSum (a+b) = oddSum a + ∑ j ∈ Finset.range b, (2*((a+j:ℕ):ℝ)+1)⁻¹ := by
  simp only [oddSum, Finset.sum_range_add]

/-- A small checked prefix and a telescoping logarithmic upper
bound certify the small odd reciprocal sum without evaluating
all 8,388,608 odd reciprocals. -/
theorem manuscript_small_odds_upper :
    packetMass (smallOdds 16777216) ≤ (1791/200 : ℚ) := by
  have hprefix : (∑ j ∈ Finset.range 128, (2*(j : ℝ)+1)⁻¹) ≤ 340777141718/100000000000 := by
    have h := Finset.sum_le_sum (s := Finset.range 128) (fun j _ => prefix_le j)
    rw [← Finset.sum_div, ← Nat.cast_sum, prefixUpper_eval] at h
    exact h
  have ht := odd_tail_le 127 8388480
  have hlast : oddLog 8388607 ≤ 24*Real.log 2 := by
    change Real.log (2*(8388607:ℝ)+1) ≤ 24*Real.log 2
    calc
      _ ≤ Real.log ((2:ℝ)^24) := Real.log_le_log (by norm_num) (by norm_num)
      _ = _ := by simpa only [Nat.cast_ofNat] using Real.log_pow (2:ℝ) 24
  have hfirst : 8*Real.log 2 - 1/255 ≤ oddLog 127 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 256/255 by norm_num)
    rw [Real.log_div (show (256:ℝ) ≠ 0 by norm_num) (show (255:ℝ) ≠ 0 by norm_num)] at h
    have he : Real.log (256:ℝ) = 8*Real.log 2 := by
      have h₈ := Real.log_pow (2:ℝ) 8
      norm_num at h₈ ⊢
      exact h₈
    change 8*Real.log 2 - 1/255 ≤ Real.log (2*(127:ℝ)+1)
    rw [he] at h
    norm_num at h ⊢
    linarith only [h]
  have htail : (∑ j ∈ Finset.range 8388480, (2*((128+j:ℕ):ℝ)+1)⁻¹) ≤
      (oddLog 8388607 - oddLog 127)/2 := by
    have he (j : ℕ) : 127+j+1 = 128+j := by omega
    simpa only [he, show (127+8388480:ℕ)=8388607 by decide] using ht
  have htotal : oddSum 8388608 ≤ (1791/200:ℝ) := by
    have hp : oddSum 128 ≤ 340777141718/100000000000 := by
      rw [oddSum]
      exact hprefix
    calc
      _ = oddSum 128 + ∑ j ∈ Finset.range 8388480, (2*((128+j:ℕ):ℝ)+1)⁻¹ :=
        oddSum_add 128 8388480
      _ ≤ 340777141718/100000000000 + (oddLog 8388607 - oddLog 127)/2 :=
        add_le_add hp htail
      _ ≤ _ := by linarith only [hlast,hfirst,Real.log_two_lt_d9]
  have hreal : ((packetMass (smallOdds 16777216) : ℚ) : ℝ) ≤ 1791/200 := by
    rw [show (16777216:ℕ)=2*8388608 by decide, cast_small_odd_mass]
    exact htotal
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hreal

#print axioms manuscript_small_odds_upper

end HS.Packets
