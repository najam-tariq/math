import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace McNewSetty

open Finset
open scoped BigOperators

variable {P : Type*} [Fintype P] [DecidableEq P]
variable {X E : P → Type*}
variable [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (E i)]

/-- A missing coordinate is controlled by its surviving residues. A
specified coordinate is controlled by the size of its fixed fiber. -/
noncomputable def capacityWeight (none : ∀ i, E i) (holes : ∀ i, Finset (X i))
    (q : ∀ i, E i → ℕ) (i : P) (e : E i) : ℕ :=
  if e=none i then (holes i).card else q i e

noncomputable def productCapacity (none : ∀ i, E i) (holes : ∀ i, Finset (X i))
    (q : ∀ i, E i → ℕ) (d : ∀ i, E i) : ℕ :=
  ∏ i, capacityWeight none holes q i (d i)

/-- No product structure of the actual uncovered set is assumed. -/
theorem class_card_le_productCapacity (none : ∀ i, E i) (holes : ∀ i, Finset (X i))
    (q : ∀ i, E i → ℕ) (U R : Finset (∀ i, X i)) (d : ∀ i, E i)
    (F : ∀ i, Finset (X i))
    (hU : ∀ x ∈ U, ∀ i, x i ∈ holes i)
    (hR : ∀ x ∈ R, ∀ i, d i≠none i → x i ∈ F i)
    (hF : ∀ i, d i≠none i → (F i).card≤q i (d i)) :
    (U ∩ R).card≤productCapacity none holes q d := by
  classical
  let G : ∀ i, Finset (X i) := fun i => if d i=none i then holes i else F i
  have hs : U∩R ⊆ Fintype.piFinset G := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    have hh := Finset.mem_inter.mp hx
    by_cases h : d i=none i
    · simpa [G,h] using hU x hh.1 i
    · simpa [G,h] using hR x hh.2 i h
  apply (Finset.card_le_card hs).trans
  rw [Fintype.card_piFinset,productCapacity]
  apply Finset.prod_le_prod' (fun i _ => ?_)
  by_cases h : d i=none i
  · simp [G,h,capacityWeight]
  · simpa [G,h,capacityWeight] using hF i h

variable [∀ i, Fintype (X i)] [∀ i, Fintype (E i)]

omit [∀ i, DecidableEq (X i)] in
/-- Summing all nontrivial classes' capacities fits inside the number of
covered residues, provided the local counts, including holes, fit. -/
theorem residual_product_capacity (none : ∀ i, E i) (holes : ∀ i, Finset (X i))
    (q : ∀ i, E i → ℕ) (U : Finset (∀ i, X i))
    (hU : ∀ x ∈ U, ∀ i, x i ∈ holes i)
    (hW : ∀ i, (∑ e : E i, capacityWeight none holes q i e)≤Fintype.card (X i)) :
    (∑ d ∈ (univ : Finset (∀ i, E i)).erase none, productCapacity none holes q d) ≤
      Fintype.card (∀ i, X i)-U.card := by
  classical
  have h0 : U.card ≤ productCapacity none holes q none := by
    have hs : U ⊆ Fintype.piFinset holes := by
      intro x hx
      exact Fintype.mem_piFinset.mpr (hU x hx)
    have hh := Finset.card_le_card hs
    simpa [productCapacity,capacityWeight] using hh
  have htotal : (∑ d : ∀ i, E i, productCapacity none holes q d) ≤ Fintype.card (∀ i, X i) := by
    unfold productCapacity
    rw [← Fintype.prod_sum,Fintype.card_pi]
    exact Finset.prod_le_prod' fun i _ => hW i
  have he := Finset.sum_erase_add (s:= (univ : Finset (∀ i, E i)))
    (f:=productCapacity none holes q) (mem_univ none)
  omega

#print axioms class_card_le_productCapacity
#print axioms residual_product_capacity

end McNewSetty
