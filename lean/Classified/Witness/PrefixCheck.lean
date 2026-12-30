module

public import Witness.ExcludedIndices

@[expose] public section

/-! A kernel-evaluable complement computation. No subtraction of
large rationals and no enumeration of the full divisor set. -/
namespace HS.AlmostSimple

noncomputable section
open Function


def prefixTotal (s : ℕ) (bad : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => prefixTotal s bad k + if s % k = 0 ∧ bad k then s/k else 0

theorem prefix_exact (s k : ℕ) (bad : ℕ → Bool) :
    removed s k bad = prefixTotal s bad k := by
  unfold removed excluded
  rw [Finset.sum_filter]
  induction k with
  | zero => rw [Finset.range_zero,Finset.sum_empty,prefixTotal]
  | succ k ih => rw [Finset.sum_range_succ,ih,prefixTotal]

def verifiesTail (s m : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (factorValue fs = s ∧ (∀ pe ∈ fs, pe.1.Prime) ∧
    factorSigma fs < s + prefixTotal s (fun _ => true) m)

theorem verifiesTail_sound {s m : ℕ} {fs : List (ℕ × ℕ)} (h : verifiesTail s m fs = true) :
    orderTail s m < s := by
  obtain ⟨hs,hp,hv⟩ := of_decide_eq_true h
  exact orderTail_certificate hp hs (by rw [prefix_exact]; exact hv)

#print axioms prefix_exact
#print axioms verifiesTail_sound
end

end HS.AlmostSimple
