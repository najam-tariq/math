module

public import Bridge.Residual

/-! It suffices to establish a scaled power lower bound, not the
exact minimal permutation degree. Retain the scaling factor in the test. -/
public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted

theorem via_power {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hn : ∃ a b : N, ¬ Commute a b)
    (hc : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1)
    {e : ExceptionalFamily} {p f : ℕ}
    (h : Actual N e p f) {a r d : ℕ} (hd : 0 < d) (hr : r ≤ 12*a)
    (size : groupOrder (p^f) e ≤ (p^f)^r)
    (hi : ∀ H : Subgroup N, H ≠ ⊤ → (p^f)^a ≤ H.index*d)
    (test : (17 * quotientMassBound (outer e (p^f) f))^24 * (d:ℚ)^12 <
      ((p^f:ℕ):ℚ)^(12*a-r)) :
    CosetIndexRepetition G := by
  classical
  have ex : ∃ m, ∃ H : Subgroup N, H ≠ ⊤ ∧ H.index = m :=
    ⟨_,⊥,bot_ne_top,rfl⟩
  obtain ⟨H,hH,hM⟩ := Nat.find_spec ex
  refine gap_bound N hn hc h (m:=Nat.find ex) (fun J hj => Nat.find_min' ex ⟨J,hj,rfl⟩) ?_
  let q : ℕ := p^f
  have hq : 0 < q := pow_pos (parameters h).1.1.pos _
  have ha : ((q:ℚ)^a)^12 ≤ ((Nat.find ex:ℚ)*d)^12 := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (show q^a ≤ (Nat.find ex)*d by rw [← hM]; exact hi H hH)
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℚ) ≤ (d:ℚ)^12)
  rw [← mul_pow]
  refine lt_of_lt_of_le ?_ ha
  rw [←pow_mul,mul_right_comm]
  apply lt_of_le_of_lt _ ((mul_lt_mul_of_pos_right test
    (show (0:ℚ) < (q:ℚ)^r by positivity)).trans_eq ?_)
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast size) (by positivity)
  · rw [←pow_add,Nat.sub_add_cancel hr,mul_comm 12 a]

#print axioms via_power
end HS.Classified
