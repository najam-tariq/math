module

public import Bridge.Residual

/-! Bounds for individual small fields without using minimum degree
tables. Only divisors below k are visited by the verifier. -/
public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted

@[expose] def Estimate (s t k : ℕ) (fs : List (ℕ × ℕ)) : Prop :=
  factorValue fs = s ∧ (∀ pe ∈ fs, pe.1.Prime) ∧
    (((factorSigma fs - prefixTotal s (fun _ => true) k : ℕ) : ℚ) * quotientMassBound t < (s:ℚ))

instance (s t k : ℕ) (fs : List (ℕ × ℕ)) : Decidable (Estimate s t k fs) := by
  unfold Estimate
  infer_instance

theorem strict_tail {s t k : ℕ} {fs : List (ℕ × ℕ)} (h : Estimate s t k fs) :
    (orderTail s k : ℚ) * quotientMassBound t < s := by
  obtain ⟨hs,hp,h⟩ := h
  let X := s.divisors.filter fun d => d*k ≤ s
  have hpos : 0 < s := hs ▸ factorValue_pos hp
  have hh : ∀ i ∈ excluded s k (fun _ => true), s/i ∉ X := by
    intro i hi hm
    obtain ⟨hlt,h0,_⟩ := Finset.mem_filter.mp hi
    obtain ⟨hd,eq,_⟩ := complementary_divisor hpos (Nat.dvd_of_mod_eq_zero h0)
    have hle := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hlt)
      (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hpos)
    exact (not_lt_of_ge (Finset.mem_filter.mp hm).2) (eq.symm.trans_lt hle)
  have he := residual_bound hp hs (Finset.filter_subset _ _) hh
  rw [prefix_exact] at he
  have hle : orderTail s k ≤ factorSigma fs - prefixTotal s (fun _ => true) k :=
    Nat.le_sub_of_add_le he
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (quotientMass_nonneg t)).trans_lt h

theorem via_tail {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    [Group.IsSolvable (G ⧸ N)] {k t : ℕ} (ht : 0 < t)
    (hd : Nat.card (G ⧸ N) ∣ t)
    (hi : ∀ H : Subgroup N, H ≠ ⊤ → k ≤ H.index)
    {fs : List (ℕ × ℕ)} (h : Estimate (Nat.card N) t k fs) :
    CosetIndexRepetition G := by
  apply normal_extension_of_solvable_quotient N ht.ne' hd
  have hq : 0 < (Nat.card N : ℚ) := by exact_mod_cast Nat.card_pos
  have hb : kernelMass N ≤ (orderTail (Nat.card N) k : ℚ) / (Nat.card N : ℚ) := by
    unfold orderTail
    rw [Nat.cast_sum]
    exact kernelMass_le_divisor_tail k hi
  refine (mul_le_mul_of_nonneg_right hb (quotientMass_nonneg _)).trans_lt ?_
  rw [div_mul_eq_mul_div,div_lt_iff₀ hq,one_mul]
  exact strict_tail h

#print axioms strict_tail
#print axioms via_tail

theorem certified {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hn : ∃ x y : N, ¬ Commute x y)
    (hc : ∀ g : G, (∀ a : N, Commute g (a:G)) → g = 1)
    {e : ExceptionalFamily} {p f k : ℕ} (h : Actual N e p f)
    {fs : List (ℕ × ℕ)} (test : Estimate (groupOrder (p^f) e) (outer e (p^f) f) k fs)
    (hi : ∀ H : Subgroup N, H ≠ ⊤ → k ≤ H.index) :
    CosetIndexRepetition G := by
  letI := schreier hn
  letI := quotient_solvable_of_outer N hc
  have hf := (parameters h).1.2.1
  have hpos : 0 < outer e (p^f) f := by
    unfold outer
    split <;> cases e <;> simp [automorphismFactor] <;> omega
  exact via_tail N hpos ((quotient_card_dvd_outer N hc).trans (outer_bound h))
    hi (fs:=fs) (by rw [(parameters h).2]; exact test)
#print axioms certified
end HS.Classified
