import NT.NetworkScience.DeletionOrdering.BarePairingCount
import NT.NetworkScience.DeletionOrdering.WeightedMatchingLaw

open Finset
open scoped Classical BigOperators

namespace Newman
noncomputable section
namespace Match

variable {A : Type*} [Fintype A]

/-- Conjugating by a transposition changes at most two matching edges. -/
def swapBare (p : Bare A) (x y : A) : Bare A :=
  relabeledBare p (Equiv.swap x y)

lemma swapBare_apply (p : Bare A) (x y z : A) :
    (swapBare p x y).1 z = Equiv.swap x y (p.1 (Equiv.swap x y z)) := by
  change Equiv.swap x y (p.1 ((Equiv.swap x y).symm z))=_
  rw [Equiv.symm_swap]

@[simp] lemma swapBare_cancel (p : Bare A) (x y : A) :
    swapBare (swapBare p x y) x y=p := by
  apply Subtype.ext
  apply Equiv.ext
  intro z
  simp only [swapBare_apply, Equiv.swap_apply_self]

def swapSupport (p : Bare A) (x y : A) : Finset A := {x,y,p.1 x,p.1 y}

lemma swapSupport_card (p : Bare A) (x y : A) : (swapSupport p x y).card ≤ 4 :=
  Finset.card_le_four

lemma swapBare_outside (p : Bare A) (x y z : A) (hz : z∉swapSupport p x y) :
    (swapBare p x y).1 z=p.1 z := by
  have hn : z≠x ∧ z≠y ∧ z≠p.1 x ∧ z≠p.1 y := by simpa [swapSupport] using hz
  have hp (u : A) (h : z≠p.1 u) : p.1 z≠u := by
    intro he
    apply h
    simpa only [p.2.involutive z] using congrArg p.1 he
  rw [swapBare_apply,Equiv.swap_apply_of_ne_of_ne hn.1 hn.2.1,
    Equiv.swap_apply_of_ne_of_ne (hp x hn.2.2.1) (hp y hn.2.2.2)]

def kernelWeight (K : A→A→ℝ) (p : Bare A) : ℝ := ∏ a : A, K a (p.1 a)

lemma kernelWeight_pos (K : A→A→ℝ) (hK : ∀ a b, 0<K a b) (p : Bare A) :
    0<kernelWeight K p :=
  Finset.prod_pos fun a _ => hK a (p.1 a)

/-- A product of positive stub weights changes by at most a fixed
factor under a two-edge switch, uniformly in the matching size. -/
theorem kernelWeight_switch_le (K : A→A→ℝ) {l u : ℝ}
    (hl : 0<l) (hlu : l≤u) (hK : ∀ a b, l≤K a b ∧ K a b≤u)
    (p : Bare A) (x y : A) :
    kernelWeight K p ≤ (u/l)^4*kernelWeight K (swapBare p x y) := by
  let q := swapBare p x y
  let S := swapSupport p x y
  let P (a : A) := K a (p.1 a)
  let Q (a : A) := K a (q.1 a)
  let R := u/l
  have hR : 1≤R := (le_div_iff₀ hl).2 (by simpa using hlu)
  have hQ (a : A) : 0≤Q a := hl.le.trans (hK _ _).1
  have hP (a : A) : 0≤P a := hl.le.trans (hK _ _).1
  have hpt (a : A) : P a≤R*Q a := calc
    _ ≤ u := (hK _ _).2
    _ = R*l := by dsimp [R]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hK _ _).1 (zero_le_one.trans hR)
  have hS : (∏ a ∈ S, P a)≤R^4*(∏ a ∈ S, Q a) := calc
    _ ≤ ∏ a ∈ S, R*Q a := Finset.prod_le_prod (fun a _ => hP a) (fun a _ => hpt a)
    _ = R^S.card*(∏ a ∈ S, Q a) := by rw [Finset.prod_mul_distrib,Finset.prod_const]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (swapSupport_card p x y))
      (Finset.prod_nonneg fun a _ => hQ a)
  have hout : (∏ a ∈ Finset.univ \ S, P a)=∏ a ∈ Finset.univ \ S, Q a := by
    apply Finset.prod_congr rfl
    intro a ha
    exact congrArg (K a) (swapBare_outside p x y a (Finset.mem_sdiff.mp ha).2).symm
  change (∏ a : A, P a)≤R^4*(∏ a : A, Q a)
  rw [← Finset.prod_sdiff (Finset.subset_univ S) (f := P),
    ← Finset.prod_sdiff (Finset.subset_univ S) (f := Q),hout,← mul_left_comm]
  exact mul_le_mul_of_nonneg_left hS (Finset.prod_nonneg fun a _ => hQ a)

#print axioms kernelWeight_switch_le

end Match
end
end Newman
