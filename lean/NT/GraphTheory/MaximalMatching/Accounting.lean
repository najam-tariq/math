import Mathlib

open Finset
open scoped BigOperators

namespace BasteMatching

/-- Excess unmatched vertices over the baseline of one per block. -/
def excess (r c : ℕ) : ℤ := (r : ℤ) + (c : ℤ) - 1

/-- Local count for a block with one more column than row.
If a row is free, at most its one missed column can be free, and it must be a port. -/
theorem local_bounds (out inn r c plus minus : ℕ)
    (hout : out ≤ 1) (hin : inn ≤ 1) (hbal : c + out + inn = r + 1)
    (hp : plus + out ≤ 1) (hm : minus + inn ≤ 1) (hports : plus + minus ≤ c)
    (hmiss : 0 < r → c ≤ 1) (honly : 0 < r → c = plus + minus) :
    (plus = 0 → excess r c ≤ (out : ℤ) - inn) ∧
    (minus = 0 → excess r c ≤ (inn : ℤ) - out) ∧
    (excess r c + out + inn ≤ 2) ∧
    (plus + minus ≤ 1) := by
  unfold excess
  interval_cases out <;> interval_cases inn <;> omega

section Flow

variable {I : Type*} [Fintype I] [DecidableEq I]

def Out (arcs : Finset (I × I)) (i : I) : ℤ :=
  ∑ a ∈ arcs, if a.1 = i then 1 else 0

def In (arcs : Finset (I × I)) (i : I) : ℤ :=
  ∑ a ∈ arcs, if a.2 = i then 1 else 0

theorem flow_identity (arcs : Finset (I × I)) (w : I → ℤ) :
    ∑ i, w i * (Out arcs i - In arcs i) =
      ∑ a ∈ arcs, (w a.1 - w a.2) := by
  classical
  simp only [Out, In, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset I)) (t := arcs)]
  simp [mul_ite]

/-- Sum the local excess with a sign chosen independently for each group.
Internal arcs cancel. Incident arcs at the one hub pay for any positive
group excess, and the hub's local bound leaves at most two in total. -/
theorem total_excess_le_two {K : Type*} [DecidableEq K]
    (arcs : Finset (I × I)) (hub : I) (group : I → K)
    (plusOpen minusOpen : I → Prop) (e : I → ℤ)
    (hstay : ∀ a ∈ arcs, a.1 ≠ hub → a.2 ≠ hub → group a.1 = group a.2)
    (hnoMix : ∀ i j, i ≠ hub → j ≠ hub → group i = group j →
      plusOpen i → ¬ minusOpen j)
    (hplus : ∀ i, ¬ plusOpen i → e i ≤ Out arcs i - In arcs i)
    (hminus : ∀ i, ¬ minusOpen i → e i ≤ In arcs i - Out arcs i)
    (hhub : e hub + Out arcs hub + In arcs hub ≤ 2) :
    (∑ i, e i) ≤ 2 := by
  classical
  let hasPlus (k : K) : Prop := ∃ i : I, i ≠ hub ∧ group i = k ∧ plusOpen i
  let w (i : I) : ℤ :=
    if i = hub then 0 else if hasPlus (group i) then -1 else 1
  have hlocal (i : I) :
      (if i = hub then 0 else e i) ≤ w i * (Out arcs i - In arcs i) := by
    by_cases hi : i = hub
    · simp [w, hi]
    · by_cases hp : hasPlus (group i)
      · have hm : ¬ minusOpen i := by
          obtain ⟨j, hj, hji, hjp⟩ := hp
          exact hnoMix j i hj hi hji hjp
        simpa [w, hi, hp, neg_sub] using hminus i hm
      · have hn : ¬ plusOpen i := fun h => hp ⟨i, hi, rfl, h⟩
        simpa [w, hi, hp] using hplus i hn
  have harc (a : I × I) (ha : a ∈ arcs) :
      w a.1 - w a.2 ≤ (if a.1 = hub then 1 else 0) + (if a.2 = hub then 1 else 0) := by
    by_cases h₁ : a.1 = hub <;> by_cases h₂ : a.2 = hub
    · simp [w, h₁, h₂]
    · by_cases hp : hasPlus (group a.2) <;> simp [w, h₁, h₂, hp]
    · by_cases hp : hasPlus (group a.1) <;> simp [w, h₁, h₂, hp]
    · simp [w, h₁, h₂, hstay a ha h₁ h₂]
  have hx : (∑ i, (if i = hub then 0 else e i)) ≤ Out arcs hub + In arcs hub := by
    calc
      _ ≤ ∑ i, w i * (Out arcs i - In arcs i) := Finset.sum_le_sum fun i _ => hlocal i
      _ = ∑ a ∈ arcs, (w a.1 - w a.2) := flow_identity arcs w
      _ ≤ ∑ a ∈ arcs, ((if a.1 = hub then 1 else 0) + (if a.2 = hub then 1 else 0)) :=
        Finset.sum_le_sum harc
      _ = _ := by simp [Out, In, Finset.sum_add_distrib]
  have heq : (∑ i, e i) = e hub + ∑ i, (if i = hub then 0 else e i) := by
    rw [← Finset.sum_erase_add _ e (Finset.mem_univ hub), add_comm]
    congr 1
    have hf : (fun i => if i = hub then 0 else e i) =
        (fun i => if i ≠ hub then e i else 0) := by
      funext i
      by_cases h : i = hub <;> simp [h]
    rw [hf, ← Finset.sum_filter]
    congr 1
    ext
    simp
  rw [heq]
  omega

end Flow

#print axioms local_bounds
#print axioms total_excess_le_two

end BasteMatching
