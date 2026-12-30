import Mathlib

namespace HS.Packets

open scoped BigOperators

def packetMass (s : Finset ℕ) : ℚ := ∑ k ∈ s, (k : ℚ)⁻¹

theorem mass_mul_common_denominator (s : Finset ℕ) {D : ℕ}
    (hdiv : ∀ k ∈ s, k ∣ D) (hpos : ∀ k ∈ s, 0 < k) :
    packetMass s * (D : ℚ) = (↑(∑ k ∈ s, D / k) : ℚ) := by
  rw [packetMass, Finset.sum_mul, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have h : (↑(D / k) : ℚ) * (k : ℚ) = D := by
    exact_mod_cast Nat.div_mul_cancel (hdiv k hk)
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast (hpos k hk).ne'
  calc
    _ = (k : ℚ)⁻¹ * ((↑(D / k) : ℚ) * (k : ℚ)) := by rw [h]
    _ = _ := by field_simp

set_option maxHeartbeats 800000 in
/-- Round the nondistinguished coefficients to multiples of the first
packet weight, then correct the distinguished coefficient exactly.
The natural numbers returned are the numerators over the common
dyadic denominator U. -/
theorem rounded_packet (s : Finset ℕ) {D U k₀ : ℕ}
    (hk₀ : k₀ ∈ s) (hD : 0 < D) (hU : 32 * D^2 < U)
    (hdiv : ∀ k ∈ s, k ∣ D) (hpos : ∀ k ∈ s, 0 < k)
    (hmass : (53/100 : ℚ) < packetMass s) (hmass₁ : packetMass s ≤ 1) :
    ∃ v : ℕ → ℕ, (∀ k ∈ s, 0 < v k ∧ v k < 2*U) ∧
      (∑ k ∈ s, v k * (D / k)) = D*U := by
  classical
  let W := packetMass s
  let c := W⁻¹
  let A := D / k₀
  let t := s.erase k₀
  let M := ∑ k ∈ t, D / k
  let r := ⌊(U : ℚ) * c / A⌋₊
  let v₀ := k₀*U - r*M
  let v (k : ℕ) := if k = k₀ then v₀ else A*r
  have hW : 0 < W := lt_trans (by norm_num) hmass
  have hc : 0 < c := inv_pos.mpr hW
  have hc₁ : 1 ≤ c := by
    change 1 ≤ W⁻¹
    rw [← one_div, le_div_iff₀ hW, one_mul]
    exact hmass₁
  have hc₂ : c < (100/53 : ℚ) := by
    change W⁻¹ < 100/53
    rw [← one_div, div_lt_iff₀ hW]
    linarith only [hmass]
  have hAk : A*k₀ = D := Nat.div_mul_cancel (hdiv k₀ hk₀)
  have hA : 0 < A := by
    apply Nat.pos_of_ne_zero
    intro hn
    rw [hn, zero_mul] at hAk
    exact hD.ne' hAk.symm
  have hAq : (0 : ℚ) < A := by exact_mod_cast hA
  have hUpos : 0 < U := by omega
  have hUq : (0 : ℚ) < U := by exact_mod_cast hUpos
  have hAc : A ≤ D := Nat.div_le_self _ _
  have hcard : s.card ≤ D := by
    have hs : s ⊆ Finset.Icc 1 D := fun k hk =>
      Finset.mem_Icc.mpr ⟨hpos k hk, Nat.le_of_dvd hD (hdiv k hk)⟩
    have hb := Finset.card_le_card hs
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hb
  have hM : M ≤ D^2 := by
    have hh : M ≤ t.card * D := by
      calc
        _ ≤ ∑ k ∈ t, D := Finset.sum_le_sum (fun k _ => Nat.div_le_self _ _)
        _ = _ := by simp
    exact hh.trans (by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.erase_subset _ _)).trans hcard))
  have hAerr : (A : ℚ) / U < 1/32 := by
    have ha' : A ≤ D^2 := by
      have hd' := Nat.mul_le_mul_left D (show 1 ≤ D by omega)
      rw [mul_one, ← pow_two] at hd'
      exact hAc.trans hd'
    have hh : (32 : ℚ) * A < U := by exact_mod_cast ((Nat.mul_le_mul_left 32 ha').trans_lt hU)
    rw [div_lt_iff₀ hUq]
    linarith only [hh]
  have hMerr : (M : ℚ) / U < 1/32 := by
    have hh : (32 : ℚ) * M < U := by exact_mod_cast ((Nat.mul_le_mul_left 32 hM).trans_lt hU)
    rw [div_lt_iff₀ hUq]
    linarith only [hh]
  have hWsum : W * (D : ℚ) = A + M := by
    have hh := mass_mul_common_denominator s hdiv hpos
    rw [← Finset.sum_erase_add s (fun k => D/k) hk₀, Nat.cast_add, add_comm] at hh
    exact hh
  have hsol : c * ((A : ℚ) + M) = D := by
    rw [← hWsum]
    change W⁻¹ * (W * (D : ℚ)) = _
    rw [← mul_assoc, inv_mul_cancel₀ hW.ne', one_mul]
  have hround_lo : (r : ℚ) * A ≤ (U : ℚ) * c := by
    apply (le_div_iff₀ hAq).1
    exact Nat.floor_le (div_nonneg (mul_nonneg hUq.le hc.le) hAq.le)
  have hround_hi : (U : ℚ) * c < ((r : ℚ)+1) * A :=
    (div_lt_iff₀ hAq).1 (Nat.lt_floor_add_one _)
  have hsum_le : c * (M : ℚ) ≤ D := by
    have hp := mul_nonneg hc.le hAq.le
    linarith only [hsol, hp]
  have hround_good : r*M ≤ k₀*U := by
    apply Nat.le_of_mul_le_mul_left _ hA
    rw [← mul_assoc A k₀ U, hAk]
    have h : ((A : ℚ)*r)*M ≤ (D : ℚ)*U := by
      calc
        _ ≤ ((U : ℚ)*c)*M :=
          mul_le_mul_of_nonneg_right (by rwa [mul_comm (A : ℚ)]) (Nat.cast_nonneg _)
        _ = (c*(M : ℚ))*U := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsum_le hUq.le
    rw [← mul_assoc]
    exact_mod_cast h
  have hv₀ : v₀ + r*M = k₀*U := Nat.sub_add_cancel hround_good
  have hNatEqu : v₀*A + (A*r)*M = D*U := by
    calc
      _ = (v₀+r*M)*A := by ring
      _ = _ := by rw [hv₀, mul_comm k₀ U, mul_assoc, mul_comm k₀ A, hAk, mul_comm]
  let q : ℚ := (↑(A*r) : ℚ) / U
  let q₀ : ℚ := (v₀ : ℚ) / U
  have hqle : q ≤ c := by
    apply (div_le_iff₀ hUq).2
    simpa only [Nat.cast_mul, mul_comm] using hround_lo
  have hqerr : c-q < (A : ℚ)/U := by
    have hh := div_lt_div_of_pos_right hround_hi hUq
    have he : ((U : ℚ)*c)/U = c := by field_simp
    rw [he, add_mul, add_div, one_mul] at hh
    have he' : (r : ℚ)*A/U = q := by simp [q, Nat.cast_mul, mul_comm]
    rw [he'] at hh
    linarith only [hh]
  have hqEq : q₀*(A : ℚ) + q*M = D := by
    have hh : (v₀ : ℚ)*A + ((A : ℚ)*r)*M = (D : ℚ)*U := by exact_mod_cast hNatEqu
    simp only [q₀, q, Nat.cast_mul]
    field_simp
    nlinarith only [hh]
  have hqAlt : q₀-c = (c-q)*M/A := by
    apply (eq_div_iff hAq.ne').2
    linarith only [hqEq,hsol]
  have hq₀lo : c ≤ q₀ := by
    have hh : 0 ≤ ((c-q)*M)/A :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hqle) (Nat.cast_nonneg _)) hAq.le
    linarith only [hqAlt,hh]
  have hq₀hi : q₀ ≤ c+(M : ℚ)/U := by
    have hh := mul_le_mul_of_nonneg_right hqerr.le (Nat.cast_nonneg M : (0:ℚ) ≤ M)
    have hb := div_le_div_of_nonneg_right hh hAq.le
    have he : ((A : ℚ)/U*M)/A = (M : ℚ)/U := by field_simp
    rw [he] at hb
    linarith only [hqAlt,hb]
  have hb₀ : 0 < q₀ ∧ q₀ < 2 := ⟨hc.trans_le hq₀lo, by linarith only [hq₀hi,hc₂,hMerr]⟩
  have hb₁ : 0 < q ∧ q < 2 :=
    ⟨by linarith only [hqerr,hAerr,hc₁], by linarith only [hqle,hc₂]⟩
  have boxes (k) : 0 < (v k : ℚ) / U ∧ (v k : ℚ) / U < 2 := by
    by_cases hk : k = k₀
    · simpa only [v, if_pos hk, q₀] using hb₀
    · simpa only [v, if_neg hk, q] using hb₁
  refine ⟨v, fun k _ => ?_, ?_⟩
  · obtain ⟨hp, hl⟩ := boxes k
    have hp' := (lt_div_iff₀ hUq).1 hp
    have hl' := (div_lt_iff₀ hUq).1 hl
    exact ⟨by exact_mod_cast (by simpa using hp' : (0:ℚ) < v k), by exact_mod_cast hl'⟩
  · rw [← Finset.sum_erase_add s (fun k => v k * (D/k)) hk₀]
    have he : ∑ k ∈ t, v k * (D/k) = (A*r)*M := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp [v,(Finset.mem_erase.mp hk).1]
    change (∑ k ∈ t, v k * (D/k)) + v k₀*A = D*U
    rw [he, add_comm]
    simpa only [v, if_pos rfl] using hNatEqu

#print axioms rounded_packet

end HS.Packets
