import NT.GroupTheory.CosetPartitions.PacketRounding

namespace HS.Packets

open scoped BigOperators

theorem binary_support (a n : ℕ) (h : n < 2^a) :
    ∃ B : Finset ℕ, B ⊆ Finset.range a ∧ (∑ b ∈ B, 2^b) = n := by
  induction a generalizing n with
  | zero =>
    simp only [pow_zero] at h
    have hn : n = 0 := by omega
    exact ⟨∅, Finset.empty_subset _, by simp [hn]⟩
  | succ a ih =>
    by_cases hl : n < 2^a
    · obtain ⟨B,hB,he⟩ := ih n hl
      exact ⟨B,hB.trans (Finset.range_mono (Nat.le_succ _)),he⟩
    · rw [pow_succ] at h
      obtain ⟨B,hB,he⟩ := ih (n-2^a) (by omega)
      have hnot : a ∉ B := fun h => Finset.notMem_range_self (hB h)
      refine ⟨insert a B, Finset.insert_subset_iff.mpr ⟨by simp, hB.trans
        (Finset.range_mono (Nat.le_succ _))⟩, ?_⟩
      rw [Finset.sum_insert hnot, he]
      omega

theorem valuation_of_odd_times_power {k : ℕ} (hk : Odd k) (e : ℕ) :
    padicValNat 2 (2^e*k) = e := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < k := by
    obtain ⟨u,hu⟩ := hk
    omega
  rw [padicValNat.mul (pow_ne_zero _ (by decide)) hpos.ne',
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hk.not_two_dvd_nat, add_zero]

theorem odd_times_power_unique {k l e f : ℕ} (hk : Odd k) (hl : Odd l)
    (h : 2^e*k = 2^f*l) : k = l ∧ e = f := by
  have he := congrArg (padicValNat 2) h
  rw [valuation_of_odd_times_power hk, valuation_of_odd_times_power hl] at he
  subst f
  exact ⟨Nat.eq_of_mul_eq_mul_left (by positivity) h,rfl⟩

private theorem reciprocal_power {a b k : ℕ} (hb : b ≤ a) (hk : 0 < k) :
    (↑(2^(a-b)*k : ℕ) : ℚ)⁻¹ = (↑(2^b : ℕ) : ℚ) / (↑(2^a*k : ℕ) : ℚ) := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h : (2 : ℚ)^a = 2^(a-b)*2^b := by
    rw [← pow_add, Nat.sub_add_cancel hb]
  have hp₀ : (2 : ℚ)^(a-b) ≠ 0 := by positivity
  have hp₁ : (2 : ℚ)^b ≠ 0 := by positivity
  have hn : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [h]
  field_simp

/-- Binary expansion takes the rounded packet to a genuinely distinct
finite set of denominators. Each emitted denominator records its odd
part and an exponent at most a. -/
theorem binary_packet (s : Finset ℕ) {D a : ℕ} (hD : 0 < D) (v : ℕ → ℕ)
    (hodd : ∀ k ∈ s, Odd k) (hdiv : ∀ k ∈ s, k ∣ D)
    (hb : ∀ k ∈ s, v k < 2 * 2^a)
    (hweight : (∑ k ∈ s, v k * (D/k)) = D*2^a) :
    ∃ out : Finset ℕ, packetMass out = 1 ∧
      (∀ n ∈ out, ∃ k ∈ s, ∃ e ≤ a, n = 2^e*k) := by
  classical
  have hp (k) (hk : k ∈ s) : 0 < k := by
    obtain ⟨u,hu⟩ := hodd k hk; omega
  have hex (k : ℕ) (hk : k ∈ s) : ∃ B : Finset ℕ,
      B ⊆ Finset.range (a+1) ∧ (∑ b ∈ B, 2^b) = v k :=
    binary_support (a+1) (v k) (by rw [pow_succ, mul_comm]; exact hb k hk)
  let B (k : ℕ) := if hk : k ∈ s then Classical.choose (hex k hk) else ∅
  have hB (k) (hk : k ∈ s) : B k ⊆ Finset.range (a+1) ∧ (∑ b ∈ B k, 2^b) = v k := by
    simpa only [B, dif_pos hk] using Classical.choose_spec (hex k hk)
  let tags := s.sigma B
  let emit (z : Σ _k : ℕ, ℕ) := 2^(a-z.2)*z.1
  have hinj : Set.InjOn emit tags := by
    rintro ⟨k,b⟩ hk ⟨l,f⟩ hl he
    obtain ⟨hks,hbB⟩ := Finset.mem_sigma.mp hk
    obtain ⟨hls,hfB⟩ := Finset.mem_sigma.mp hl
    have hb₀ : b ≤ a := Nat.le_of_lt_succ (Finset.mem_range.mp ((hB k hks).1 hbB))
    have hf₀ : f ≤ a := Nat.le_of_lt_succ (Finset.mem_range.mp ((hB l hls).1 hfB))
    change 2^(a-b)*k = 2^(a-f)*l at he
    obtain ⟨hkEq,heEq⟩ := odd_times_power_unique (hodd k hks) (hodd l hls) he
    have hbf : b = f := by omega
    subst l; subst f; rfl
  refine ⟨tags.image emit, ?_, ?_⟩
  · unfold packetMass
    rw [Finset.sum_image hinj]
    dsimp only [tags]
    rw [Finset.sum_sigma]
    have hinner (k) (hk : k ∈ s) :
        (∑ b ∈ B k, (↑(2^(a-b)*k : ℕ) : ℚ)⁻¹) =
          (v k : ℚ) / (↑(2^a*k : ℕ) : ℚ) := by
      rw [← (hB k hk).2, Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro b hh
      exact reciprocal_power (by have := Finset.mem_range.mp ((hB k hk).1 hh); omega) (hp k hk)
    change (∑ k ∈ s, ∑ b ∈ B k, (↑(2^(a-b)*k : ℕ) : ℚ)⁻¹) = 1
    calc
      _ = ∑ k ∈ s, (v k : ℚ) / (↑(2^a*k : ℕ) : ℚ) :=
        Finset.sum_congr rfl hinner
      _ = ∑ k ∈ s, ((↑(v k*(D/k) : ℕ) : ℚ) / (↑(D*2^a : ℕ) : ℚ)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkn : (k : ℚ) ≠ 0 := by exact_mod_cast (hp k hk).ne'
        have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
        have hpow : (2 : ℚ)^a ≠ 0 := by positivity
        have hc : (↑(D/k) : ℚ) = (D : ℚ)/k := by
          apply (eq_div_iff hkn).mpr
          exact_mod_cast Nat.div_mul_cancel (hdiv k hk)
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hc]
        field_simp
      _ = _ := by
        rw [← Finset.sum_div, ← Nat.cast_sum, hweight, div_self]
        exact_mod_cast (show D*2^a ≠ 0 by positivity)
  · intro n hn
    obtain ⟨⟨k,b⟩,hkb,rfl⟩ := Finset.mem_image.mp hn
    exact ⟨k,(Finset.mem_sigma.mp hkb).1,a-b,Nat.sub_le _ _,rfl⟩

#print axioms binary_support
#print axioms odd_times_power_unique
#print axioms binary_packet

end HS.Packets
