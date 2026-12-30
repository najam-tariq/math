import NT.GroupTheory.CosetPartitions.PrivateQuotients

namespace HS.PrivateCoordinates

open HS.Fibres
open scoped BigOperators

variable {I A T : Type*} {P X : I → Type*} [DecidableEq I]
    [Group A] [∀ i, Group (P i)] [MulAction A T] [∀ i, MulAction (P i) (X i)]

def privateStabilizer (x₀ : ∀ i, X i) (i : I) : Subgroup (∀ i, P i) :=
  (MulAction.stabilizer (P i) (x₀ i)).comap (Pi.evalMonoidHom P i)

theorem privateStabilizer_order [∀ i, MulAction.IsPretransitive (P i) (X i)]
    (x₀ : ∀ i, X i) (i : I) :
    Nat.card (privateStabilizer (P := P) x₀ i) * Nat.card (X i) = Nat.card (∀ i, P i) := by
  have hsurj : Function.Surjective (Pi.evalMonoidHom P i) :=
    fun z => ⟨Pi.mulSingle i z, Pi.mulSingle_eq_same i z⟩
  have hidx : (privateStabilizer (P := P) x₀ i).index = Nat.card (X i) := by
    rw [privateStabilizer, Subgroup.index_comap_of_surjective _ hsurj,
      MulAction.index_stabilizer_of_transitive]
  rw [← hidx, Subgroup.card_mul_index]

omit [DecidableEq I] in
/-- On the tag fibre of a first-coordinate group element, the cell
has size exactly the private stabilizer order if its tag matches,
and is empty otherwise. -/
theorem roster_tag_fibre_card [DecidableEq T] (t₀ : T) (x₀ : ∀ i, X i) (i : I)
    (a : RosterGroup A P) (q : A) :
    Nat.card (fibreCell tagMap (roster t₀ x₀ i) a q) =
      if q • t₀ = a.1 • t₀ then Nat.card (privateStabilizer (P := P) x₀ i) else 0 := by
  classical
  by_cases h : q • t₀ = a.1 • t₀
  · rw [if_pos h]
    apply Nat.card_congr
    exact {
      toFun := fun x => ⟨a.2⁻¹ * x.1.2, by
        have hx := (cell_roster_mem _ _ _ _ _).1 x.2.2
        change ((a.2 i)⁻¹ * x.1.2 i) • x₀ i = x₀ i
        simpa only [mul_smul, inv_smul_eq_iff] using hx.2⟩
      invFun := fun z => ⟨(q,a.2*z.1), rfl, (cell_roster_mem _ _ _ _ _).2 ⟨h, by
        have hz := z.2
        change z.1 i • x₀ i = x₀ i at hz
        change ((a.2 i) * (z.1 i)) • x₀ i = _
        rw [mul_smul, hz]⟩⟩
      left_inv := fun x => Subtype.ext (Prod.ext x.2.1.symm (by simp))
      right_inv := fun z => Subtype.ext (by simp)
    }
  · haveI : IsEmpty (fibreCell tagMap (roster t₀ x₀ i) a q) := ⟨fun x => by
      apply h
      have he : x.1.1 = q := x.2.1
      rw [← he]
      exact ((cell_roster_mem _ _ _ _ _).1 x.2.2).1⟩
    simp [h]

omit [DecidableEq I] in
theorem whole_tag_fibre_card (q : A) :
    Nat.card (fibreCell (tagMap (A := A) (P := P)) ⊤ 1 q) = Nat.card (∀ i, P i) := by
  apply Nat.card_congr
  exact {
    toFun := fun x => x.1.2
    invFun := fun y => ⟨(q,y), rfl, by simp [cell]⟩
    left_inv := fun x => Subtype.ext (Prod.ext x.2.1.symm rfl)
    right_inv := fun _ => rfl
  }

section Balanced

variable [Fintype I] [DecidableEq T] [∀ i, Finite (X i)]
  [MulAction.IsPretransitive A T] [∀ i, MulAction.IsPretransitive (P i) (X i)]

/-- Each tag receives one packet of reciprocal mass one. The fixed
placement therefore has exact counts on every tag fibre. -/
theorem exact_tag_balance (t₀ : T) (x₀ : ∀ i, X i) (row : I → T)
    (balance : ∀ t : T, (∑ i, if row i = t then (Nat.card (X i) : ℚ)⁻¹ else 0) = 1) :
    ∃ a : I → RosterGroup A P, (∀ i, (a i).1 • t₀ = row i) ∧
      ∀ q : A, ∑ i, Nat.card (fibreCell tagMap (roster t₀ x₀ i) (a i) q) =
        Nat.card (fibreCell (tagMap (A := A) (P := P)) ⊤ 1 q) := by
  classical
  choose h hh using fun i => MulAction.exists_smul_eq A t₀ (row i)
  let a : I → RosterGroup A P := fun i => (h i,1)
  refine ⟨a, hh, fun q => ?_⟩
  simp_rw [roster_tag_fibre_card, whole_tag_fibre_card]
  have hr (i : I) : (a i).1 • t₀ = row i := hh i
  simp_rw [hr]
  have hc (i : I) :
      (Nat.card (privateStabilizer (P := P) x₀ i) : ℚ) =
        (Nat.card (∀ i, P i) : ℚ) * (Nat.card (X i) : ℚ)⁻¹ := by
    haveI : Nonempty (X i) := ⟨x₀ i⟩
    have hne : (Nat.card (X i) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    rw [← div_eq_mul_inv, eq_div_iff hne]
    exact_mod_cast privateStabilizer_order x₀ i
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_sum, ← mul_one (Nat.card (∀ i, P i) : ℚ), ← balance (q•t₀), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ht : row i = q • t₀
  · simp [ht, hc]
  · simp [ht, Ne.symm ht]

end Balanced

#print axioms roster_tag_fibre_card
#print axioms exact_tag_balance

end HS.PrivateCoordinates
