import NT.Combinatorics.DickeyRosenberg.Trees
import Mathlib.Data.Nat.Log

namespace DickeyRosenberg
open Set

def perfect : ℕ → Tree
  | 0 => .leaf
  | h+1 => .fork (perfect h) (perfect h)

/-- Expand the first e leaves of a perfect tree of height h into cherries.
Beyond the last position the definition saturates. -/
def expandPrefix : ℕ → ℕ → Tree
  | 0, e => if e=0 then .leaf else .fork .leaf .leaf
  | h+1, e => .fork (expandPrefix h (min e (2^h))) (expandPrefix h (e-2^h))

theorem prefix_zero (h : ℕ) : expandPrefix h 0=perfect h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [expandPrefix,perfect,ih]

theorem prefix_full (h : ℕ) : expandPrefix h (2^h)=perfect (h+1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have he : (2:ℕ)^(h+1)=2^h+2^h := by rw [pow_succ]; omega
    simp only [expandPrefix,perfect,he]
    rw [min_eq_right (Nat.le_add_right (2^h) (2^h)),Nat.add_sub_cancel]
    exact congrArg (fun t => Tree.fork t t) ih

theorem prefix_size {h e : ℕ} (he : e≤2^h) :
    (expandPrefix h e).size=2^h+e := by
  induction h generalizing e with
  | zero => simp [expandPrefix]; split <;> simp_all [Tree.size] <;> omega
  | succ h ih =>
    have hpow : (2:ℕ)^(h+1)=2^h+2^h := by rw [pow_succ]; omega
    simp only [expandPrefix,Tree.size]
    rw [ih (min_le_right _ _),ih (by omega : e-2^h≤2^h)]
    omega

theorem prefix_mono (h : ℕ) {a b : ℕ} (hAB : a≤b) :
    (expandPrefix h a).positions ⊆ (expandPrefix h b).positions := by
  induction h generalizing a b with
  | zero =>
    by_cases ha : a=0
    · simp [expandPrefix,ha,Tree.positions]
    · have hb : b≠0 := by omega
      simp [expandPrefix,ha,hb]
  | succ h ih =>
    intro p
    apply Tree.cases_position (p := p)
    · simp [expandPrefix]
    · intro q
      simp only [expandPrefix,Tree.mem_fork_false]
      intro hx
      exact ih (min_le_min_right (2^h) hAB) hx
    · intro q
      simp only [expandPrefix,Tree.mem_fork_true]
      intro hx
      exact ih (Nat.sub_le_sub_right hAB (2^h)) hx

theorem perfect_step (h : ℕ) : (perfect h).positions ⊆ (perfect (h+1)).positions := by
  simpa only [prefix_zero,prefix_full] using prefix_mono h (Nat.zero_le (2^h))

theorem perfect_mono {h k : ℕ} (hk : h≤k) : (perfect h).positions ⊆ (perfect k).positions :=
  monotone_nat_of_le_succ perfect_step hk

theorem prefix_join_mirror_size {h e f : ℕ} (he : e≤2^h) (hf : f≤2^h) :
    ((expandPrefix h e).join (expandPrefix h f).mirror).size=2^h+min (2^h) (e+f) := by
  induction h generalizing e f with
  | zero =>
    have he' : e=0 ∨ e=1 := by omega
    have hf' : f=0 ∨ f=1 := by omega
    rcases he' with rfl|rfl <;> rcases hf' with rfl|rfl <;> decide
  | succ h ih =>
    have hpow : (2:ℕ)^(h+1)=2^h+2^h := by rw [pow_succ]; omega
    simp only [expandPrefix,Tree.mirror,Tree.join,Tree.size]
    rw [ih (min_le_right _ _) (by omega : f-2^h≤2^h),
      ih (by omega : e-2^h≤2^h) (min_le_right _ _)]
    omega

theorem prefix_meet_mirror_size {h e f : ℕ} (he : e≤2^h) (hf : f≤2^h) :
    ((expandPrefix h e).meet (expandPrefix h f).mirror).size=2^h+(e+f-2^h) := by
  have h₁ := (expandPrefix h e).sizes_join_meet (expandPrefix h f).mirror
  rw [prefix_join_mirror_size he hf,Tree.size_mirror,prefix_size he,prefix_size hf] at h₁
  omega

def canonical (n : ℕ) : Tree := expandPrefix (Nat.log2 n) (n-2^Nat.log2 n)

theorem canonical_size {n : ℕ} (hn : 0<n) : (canonical n).size=n := by
  have h₁ := Nat.log2_self_le hn.ne'
  have h₂ := Nat.lt_log2_self (n := n)
  unfold canonical
  rw [prefix_size (by rw [pow_succ] at h₂; omega)]
  omega

theorem canonical_in_layer {n h : ℕ} (h₁ : 2^h≤n) (h₂ : n≤2^(h+1)) :
    canonical n=expandPrefix h (n-2^h) := by
  have hp : (0:ℕ)<2^h := by positivity
  by_cases hEq : n=2^(h+1)
  · rw [hEq]
    unfold canonical
    rw [Nat.log2_two_pow,Nat.sub_self,prefix_zero]
    have hpow : (2:ℕ)^(h+1)=2^h+2^h := by rw [pow_succ]; omega
    have he : 2^(h+1)-2^h=2^h := by omega
    rw [he,prefix_full]
  · have hL : Nat.log2 n=h := by
      apply le_antisymm
      · have hh : n<2^(h+1) := by omega
        exact Nat.lt_succ_iff.mp ((Nat.log2_lt (by omega : n≠0)).mpr hh)
      · exact (Nat.le_log2 (by omega : n≠0)).mpr h₁
    simp only [canonical,hL]

theorem canonical_mono {n m : ℕ} (hn : 0<n) (hnm : n ≤ m) :
    (canonical n).positions ⊆ (canonical m).positions := by
  let hn₂ := Nat.log2 n
  let hm₂ := Nat.log2 m
  have hle : hn₂ ≤ hm₂ := (Nat.le_log2 (show m≠0 by omega)).mpr
    ((Nat.log2_self_le hn.ne').trans hnm)
  by_cases he : hn₂=hm₂
  · have hAB : n - 2^hn₂ ≤ m - 2^hm₂ := by rw [he]; omega
    unfold canonical
    have hh : Nat.log2 n=Nat.log2 m := he
    rw [hh]
    exact prefix_mono hm₂ (by simpa only [he] using hAB)
  · have hs : hn₂+1≤hm₂ := by omega
    have hx : n-2^hn₂≤2^hn₂ := by
      have h := Nat.lt_log2_self (n := n)
      change n<2^(hn₂+1) at h
      rw [pow_succ] at h
      omega
    have hA : (canonical n).positions ⊆ (perfect (hn₂+1)).positions := by
      simpa only [canonical,prefix_full] using prefix_mono hn₂ hx
    have hB : (perfect hm₂).positions ⊆ (canonical m).positions := by
      simpa only [canonical,prefix_zero] using prefix_mono hm₂ (Nat.zero_le (m-2^hm₂))
    exact hA.trans ((perfect_mono hs).trans hB)

/-- The root decomposition seen directly in the expandPrefix construction. It is
also the root split of Theorem 7, with the two children unordered. -/
theorem canonical_fork_layer {n h : ℕ} (hn : 2*2^h≤n) (hN : n≤4*2^h) :
    canonical n =
      .fork (canonical (2^h+min (n-2*2^h) (2^h)))
            (canonical (2^h+(n-2*2^h-2^h))) := by
  have hpow : (2:ℕ)^(h+1)=2*2^h := by rw [pow_succ]; omega
  have hpow' : (2:ℕ)^(h+1+1)=4*2^h := by rw [pow_succ,hpow]; omega
  have hA : canonical (2^h + min (n-2*2^h) (2^h)) = expandPrefix h (min (n-2*2^h) (2^h)) := by
    rw [canonical_in_layer (by omega : 2^h≤2^h+min (n-2*2^h) (2^h)) (by omega)]
    simp
  have hB : canonical (2^h + (n-2*2^h-2^h)) = expandPrefix h (n-2*2^h-2^h) := by
    rw [canonical_in_layer (by omega : 2^h≤2^h+(n-2*2^h-2^h)) (by omega)]
    simp
  rw [canonical_in_layer (by omega : 2^(h+1)≤n) (by omega),hA,hB]
  simp only [expandPrefix,hpow]

theorem canonical_has_fork {n : ℕ} (hn : 2≤n) :
    ∃ l r : ℕ, 0<r ∧ r≤l ∧ l+r=n ∧
      canonical n = Tree.fork (canonical l) (canonical r) := by
  let h := Nat.log2 n
  have h₀ : 1≤h := (Nat.le_log2 (by omega : n≠0)).mpr (by simpa using hn)
  let k := h-1
  have hk : k+1=h := by omega
  have hp : (2:ℕ)^(k+1)=2*2^k := by rw [pow_succ]; omega
  have hlow : (2:ℕ)^(k+1)≤n := by rw [hk]; exact Nat.log2_self_le (by omega)
  have hhigh : n<(2:ℕ)^(k+1+1) := by rw [hk]; exact Nat.lt_log2_self
  rw [hp] at hlow
  rw [pow_succ,hp] at hhigh
  let a : ℕ := 2^k
  have ha : 0<a := by dsimp [a]; positivity
  refine ⟨a+min (n-2*a) a,a+(n-2*a-a),?_,?_,?_,
    canonical_fork_layer hlow (by omega)⟩
  · omega
  · change a+(n-2*a-a) ≤ a+min (n-2*a) a
    change n<2*a*2 at hhigh
    omega
  · change a+min (n-2*a) a+(a+(n-2*a-a))=n
    change 2*a≤n at hlow
    omega

theorem join_of_subset {A B : Tree} (h : A.positions ⊆ B.positions) :
    A.join B=B := Tree.positions_injective (by rw [Tree.positions_join,union_eq_right.mpr h])

theorem meet_of_subset {A B : Tree} (h : A.positions ⊆ B.positions) :
    A.meet B=A := Tree.positions_injective (by rw [Tree.positions_meet,inter_eq_left.mpr h])

#print axioms canonical_fork_layer
end DickeyRosenberg
