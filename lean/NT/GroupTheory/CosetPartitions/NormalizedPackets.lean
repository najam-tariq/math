import NT.GroupTheory.CosetPartitions.PacketSelection
import NT.GroupTheory.CosetPartitions.PacketBinary
import NT.GroupTheory.CosetPartitions.DivisorSupply

namespace HS.Packets

open scoped BigOperators

theorem rounding_budget {D B : ℕ} (hD : D < 2^B) :
    32*D^2 < 2^(2*B+5) := by
  have hh : D^2 < (2^B)^2 := Nat.pow_lt_pow_left hD (by decide)
  rw [pow_add, Nat.mul_comm 2 B, pow_mul, show (2:ℕ)^5 = 32 by decide,
    mul_comm (((2:ℕ)^B)^2) 32]
  exact Nat.mul_lt_mul_of_pos_left hh (by decide : 0 < 32)

theorem normalize_odd_packet (s : Finset ℕ) {D a : ℕ} (hD : 0 < D)
    (hbudget : 32*D^2 < 2^a)
    (hmass : (53/100 : ℚ) < packetMass s) (hmass₁ : packetMass s ≤ 1)
    (hodd : ∀ k ∈ s, Odd k) (hdiv : ∀ k ∈ s, k ∣ D) :
    ∃ out : Finset ℕ, packetMass out = 1 ∧
      ∀ n ∈ out, ∃ k ∈ s, ∃ e ≤ a, n = 2^e*k := by
  have hs : s.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    rw [he, packetMass, Finset.sum_empty] at hmass
    norm_num at hmass
  obtain ⟨k₀,hk₀⟩ := hs
  have hp (k : ℕ) (hk : k ∈ s) : 0 < k := by
    obtain ⟨u,hu⟩ := hodd k hk
    omega
  obtain ⟨v,hv,hw⟩ := rounded_packet s hk₀ hD hbudget hdiv hp hmass hmass₁
  exact binary_packet s hD v hodd hdiv (fun k hk => (hv k hk).2) hw

/-- The whole packet construction from the two numerical inputs:
available reciprocal mass, and an upper bound on the common divisor
product. Distinctness across all five packets follows from the odd
part, not from comparing the final integers individually. -/
theorem five_packets_from_large_divisor_mass (P : Finset ℕ) {T B : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hodd : 2 ∉ P) (hT : 3 ≤ T)
    (hB : fourthProduct P < 2^B)
    (hmass : (5 : ℚ)*(53/100 + (T : ℚ)⁻¹) < packetMass (largeDivisors P T)) :
    ∃ out : Fin 5 → Finset ℕ, (∀ i, packetMass (out i) = 1) ∧
      Pairwise (fun i j => Disjoint (out i) (out j)) ∧
      ∀ i n, n ∈ out i → ∃ k ∈ largeDivisors P T, ∃ e ≤ 2*B+5, n = 2^e*k := by
  let s := largeDivisors P T
  have hwt (k) (hk : k ∈ s) : (k : ℚ)⁻¹ ≤ (T : ℚ)⁻¹ := by
    have hl := (Finset.mem_filter.mp hk).2
    have hTq : (0 : ℚ) < T := by exact_mod_cast (show 0 < T by omega)
    exact inv_anti₀ hTq (by exact_mod_cast hl.le)
  obtain ⟨t, ht, hw, hd⟩ := disjoint_packets 5 s
    (by norm_num : (0 : ℚ) ≤ 53/100) (inv_nonneg.mpr (Nat.cast_nonneg T)) (by simpa using hmass) hwt
  have hupper : (53/100 + (T : ℚ)⁻¹) ≤ 1 := by
    have h := inv_anti₀ (by norm_num : (0 : ℚ) < 3) (by exact_mod_cast hT : (3 : ℚ) ≤ T)
    linarith only [h]
  have exh (i : Fin 5) : ∃ out : Finset ℕ, packetMass out = 1 ∧
      ∀ n ∈ out, ∃ k ∈ t i, ∃ e ≤ 2*B+5, n = 2^e*k := by
    apply normalize_odd_packet (t i) (fourth_product_pos P hP) (rounding_budget hB)
      (hw i).1 ((hw i).2.trans hupper)
    · intro k hk
      exact odd_divisor_fourth_product P hP hodd (Finset.mem_filter.mp (ht i hk)).1
    · intro k hk
      exact Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (ht i hk)).1
  choose out hm ho using exh
  refine ⟨out,hm, ?_, ?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro n hni hnj
    obtain ⟨k,hki,e,_,hke⟩ := ho i n hni
    obtain ⟨l,hlj,f,_,hlf⟩ := ho j n hnj
    have hk := odd_divisor_fourth_product P hP hodd (Finset.mem_filter.mp (ht i hki)).1
    have hl := odd_divisor_fourth_product P hP hodd (Finset.mem_filter.mp (ht j hlj)).1
    obtain ⟨rfl,_⟩ := odd_times_power_unique hk hl (hke.symm.trans hlf)
    exact Finset.disjoint_left.mp (hd hij) hki hlj
  · intro i n hn
    obtain ⟨k,hk,e,he,hn⟩ := ho i n hn
    exact ⟨k,ht i hk,e,he,hn⟩

#print axioms five_packets_from_large_divisor_mass

end HS.Packets
