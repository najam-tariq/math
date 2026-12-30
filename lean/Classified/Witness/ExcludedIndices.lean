module

public import Witness.DistinctExtension
public import Witness.TableCertificate

@[expose] public section

/-! Remove impossible indices from a factored bound for the sum of
divisors. Evaluate a short prefix even when the order is enormous. -/
namespace HS.AlmostSimple

noncomputable section
open Function

def excluded (s k : ℕ) (bad : ℕ → Bool) : Finset ℕ :=
  (Finset.range k).filter fun i => s % i = 0 ∧ bad i

def removed (s k : ℕ) (bad : ℕ → Bool) : ℕ :=
  ∑ i ∈ excluded s k bad, s / i

theorem complementary_divisor {s i : ℕ} (hs : 0 < s) (hi : i ∣ s) :
    s / i ∈ s.divisors ∧ s / i * i = s ∧ s / (s / i) = i := by
  have h := Nat.div_mul_cancel hi
  have hv : s / i ∣ s := ⟨i,h.symm⟩
  exact ⟨Nat.mem_divisors.mpr ⟨hv,hs.ne'⟩,h,
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos hv hs)
      ((Nat.mul_div_cancel' hv).trans h.symm)⟩

theorem residual_bound {s k : ℕ} {bad : ℕ → Bool} {xs : Finset ℕ}
    {fs : List (ℕ × ℕ)} (hf : ∀ pe ∈ fs, pe.1.Prime) (hs : factorValue fs = s)
    (hx : xs ⊆ s.divisors) (hn : ∀ i ∈ excluded s k bad, s / i ∉ xs) :
    xs.sum id + removed s k bad ≤ factorSigma fs := by
  let a := excluded s k bad
  let b := a.image (s / ·)
  have hpos : 0 < s := hs ▸ factorValue_pos hf
  have he (i) (hi : i ∈ a) := complementary_divisor hpos
    (Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hi).2.1)
  have inj : Set.InjOn (s / ·) (↑a : Set ℕ) := by
    intro i hi j hj hij
    exact (he i hi).2.2.symm.trans
      ((congrArg (s / ·) hij).trans (he j hj).2.2)
  have hdis : Disjoint xs b := by
    apply Finset.disjoint_left.mpr
    intro x hxx hxb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hxb
    exact hn i hi hxx
  have hsub : xs ∪ b ⊆ s.divisors := by
    refine Finset.union_subset hx ?_
    intro d hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
    exact (he i hi).1
  have hb := factorDivisors_sum_le fs
  rw [factorDivisors_correct hf,hs] at hb
  have hc := (Finset.sum_le_sum_of_subset (f:=id) hsub).trans hb
  rw [Finset.sum_union hdis] at hc
  unfold b at hc
  rw [Finset.sum_image inj] at hc
  exact hc

#print axioms complementary_divisor
#print axioms residual_bound
theorem orderTail_certificate {s k : ℕ} {fs : List (ℕ × ℕ)}
    (hf : ∀ pe ∈ fs, pe.1.Prime) (hs : factorValue fs = s)
    (h : factorSigma fs < s + removed s k (fun _ => true)) :
    orderTail s k < s := by
  let xs := s.divisors.filter fun x => x*k ≤ s
  have hpos : 0 < s := hs ▸ factorValue_pos hf
  have hn : ∀ i ∈ excluded s k (fun _ => true), s / i ∉ xs := by
    intro i hi hx
    obtain ⟨hi,hz,_⟩ := Finset.mem_filter.mp hi
    obtain ⟨hd,he,_⟩ := complementary_divisor hpos (Nat.dvd_of_mod_eq_zero hz)
    have hp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hpos
    have ht := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hi) hp
    exact (not_lt_of_ge (Finset.mem_filter.mp hx).2) (he.symm.trans_lt ht)
  have hbound := residual_bound hf hs (Finset.filter_subset _ _) hn
  exact Nat.lt_of_add_lt_add_right (hbound.trans_lt h)

theorem orderTail_antitone {s k k' : ℕ} (hk : k ≤ k') :
    orderTail s k' ≤ orderTail s k := by
  apply Finset.sum_le_sum_of_subset
  intro x hx
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
    (Nat.mul_le_mul_left x hk).trans (Finset.mem_filter.mp hx).2⟩

#print axioms orderTail_certificate
#print axioms orderTail_antitone

end

end HS.AlmostSimple
