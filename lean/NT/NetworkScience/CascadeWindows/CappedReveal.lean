import Mathlib.Data.List.Infix
import Mathlib.Tactic

namespace Watts

structure ScanResult (α : Type*) where
  seen : List α
  passed : Bool

/-- Inspect edges in order. Stop on a present edge outside the fresh
pool or upon seeing the first positive edge over budget. The stopping
edge itself is recorded. A test reaching the end passed the edge
screen; its threshold can then be tested at its exact degree. -/
def cappedReveal {α : Type*} (edge fresh : α → Bool) :
    List α → ℕ → ScanResult α
  | [], _ => ⟨[],true⟩
  | x::xs,K =>
    if edge x then
      if fresh x && (K != 0) then
        let r := cappedReveal edge fresh xs (K-1)
        ⟨x::r.seen,r.passed⟩
      else ⟨[x],false⟩
    else
      let r := cappedReveal edge fresh xs K
      ⟨x::r.seen,r.passed⟩

/-- The scan sees a prefix, records at most one more positive edge
than budgeted, and accepts exactly the original conservative screen. -/
theorem cappedReveal_spec {α : Type*} (edge fresh : α → Bool) (xs : List α) (K : ℕ) :
    let r := cappedReveal edge fresh xs K
    r.seen <+: xs ∧ (r.seen.filter edge).length ≤ K+1 ∧
      (r.passed = true ↔
        (∀ x ∈ xs, edge x = true → fresh x = true) ∧ (xs.filter edge).length ≤ K) ∧
      (r.passed = true → r.seen = xs) := by
  induction xs generalizing K with
  | nil => simp [cappedReveal]
  | cons x xs ih =>
    cases he : edge x <;> cases hf : fresh x <;> cases K <;>
      simp_all [cappedReveal]

/-- Two graphs that agree on every inspected edge produce the same
stopped scan. Uninspected edges impose no constraints on its history. -/
theorem cappedReveal_congr_seen {α : Type*} (a b fresh : α → Bool) (xs : List α) (K : ℕ)
    (h : ∀ x ∈ (cappedReveal a fresh xs K).seen, a x = b x) :
    cappedReveal a fresh xs K = cappedReveal b fresh xs K := by
  induction xs generalizing K with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ∈ (cappedReveal a fresh (x::xs) K).seen := by
      by_cases h₁ : a x = true <;> by_cases h₂ : fresh x = true ∧ K ≠ 0 <;>
        simp [cappedReveal,h₁,h₂]
    have hab := h x hx
    simp only [cappedReveal,← hab]
    by_cases ha : a x = true
    · by_cases hq : fresh x = true ∧ K ≠ 0
      · have htail : ∀ y ∈ (cappedReveal a fresh xs (K-1)).seen, a y = b y := by
          simpa [cappedReveal,ha,hq] using fun y hy => h y (by
            simpa [cappedReveal,ha,hq] using
              List.mem_cons_of_mem x (show y ∈ (cappedReveal a fresh xs (K-1)).seen from hy))
        simp [ha,hq,ih (K-1) htail]
      · simp [ha,hq]
    · have htail : ∀ y ∈ (cappedReveal a fresh xs K).seen, a y = b y := by
        intro y hy
        apply h
        simpa [cappedReveal,ha] using List.mem_cons_of_mem x hy
      simp [ha,ih K htail]

/-- A stopped scan drops no more queued labels than a full scan.
The same edge-and-mark test determines the number of new children
in either scan. Thus the full scan upper-bounds the decreasing
power potential of the stopped queue, pointwise. -/
theorem cappedReveal_queue_power_le {α : Type*} (edge fresh queued : α → Bool)
    (xs : List α) (K q children : ℕ) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    let r := cappedReveal edge fresh xs K
    s^(q-(r.seen.filter (fun x => edge x && queued x)).length+children) ≤
      s^(q-(xs.filter (fun x => edge x && queued x)).length+children) := by
  dsimp
  apply pow_le_pow_of_le_one hs₀ hs₁
  have h := ((cappedReveal_spec edge fresh xs K).1.sublist.filter
    (fun x => edge x && queued x)).length_le
  omega

/-- The stopped scan and the full scan award the same reproduction:
zero on a failed test, otherwise the exact fresh count provided the
mark is vulnerable at the degree given by that count and one parent. -/
theorem cappedReveal_reward {α : Type*} (edge fresh : α → Bool) (markPass : ℕ → Bool)
    (xs : List α) (K : ℕ) [Decidable ((∀ x ∈ xs, edge x = true → fresh x = true) ∧
      (xs.filter edge).length ≤ K)] :
    let r := cappedReveal edge fresh xs K
    (if r.passed && markPass ((r.seen.filter edge).length+1)
      then (r.seen.filter edge).length else 0) =
      if ((∀ x ∈ xs, edge x = true → fresh x = true) ∧ (xs.filter edge).length ≤ K) ∧
        markPass ((xs.filter edge).length+1) = true
      then (xs.filter edge).length else 0 := by
  classical
  let r := cappedReveal edge fresh xs K
  have h := cappedReveal_spec edge fresh xs K
  by_cases hp : r.passed = true
  · have hf := h.2.2.1.mp hp
    have he : r.seen = xs := h.2.2.2 hp
    change (if r.passed && markPass ((r.seen.filter edge).length+1)
      then (r.seen.filter edge).length else 0) = _
    simp only [hp,he,Bool.true_and]
    by_cases hm : markPass ((xs.filter edge).length+1) = true
    · rw [if_pos hm,if_pos ⟨hf,hm⟩]
    · rw [if_neg hm,if_neg (fun hc => hm hc.2)]
  · have hf : ¬((∀ x ∈ xs, edge x = true → fresh x = true) ∧ (xs.filter edge).length ≤ K) :=
      fun hc => hp (h.2.2.1.mpr hc)
    change (if r.passed && markPass ((r.seen.filter edge).length+1)
      then (r.seen.filter edge).length else 0) = _
    simp [hp,hf]

#print axioms cappedReveal_spec
#print axioms cappedReveal_congr_seen
#print axioms cappedReveal_queue_power_le
#print axioms cappedReveal_reward

end Watts
