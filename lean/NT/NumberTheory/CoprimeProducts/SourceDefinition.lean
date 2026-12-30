import NT.NumberTheory.CoprimeProducts.Covering

namespace McNewSetty

open Finset

noncomputable section

/-- A choice is either the omission of a divisor modulus or one residue
in its own residue ring, as in the source definition. -/
abbrev SourceChoices (n : ℕ) := ∀ d : ActiveDivisor n, Option (ZMod d.val)

def sourceCover {n : ℕ} [NeZero n] (a : SourceChoices n) : Finset (ZMod n) :=
  univ.biUnion fun d => (a d).elim ∅ (residueFiber d.dvd)

theorem sourceCover_eq_optionalCover {n : ℕ} [NeZero n] (a : SourceChoices n) :
    ∃ b : ActiveDivisor n → Option (ZMod n), sourceCover a=optionalCover b := by
  classical
  let b (d : ActiveDivisor n) := (a d).map (Function.surjInv (ZMod.castHom_surjective d.dvd))
  refine ⟨b,?_⟩
  unfold sourceCover optionalCover
  apply Finset.biUnion_congr rfl
  intro d _
  cases he : a d with
  | none => simp [b,he]
  | some y =>
    simp only [b,he,Option.elim_some,Option.map_some,chosenFiber]
    rw [Function.surjInv_eq (ZMod.castHom_surjective d.dvd) y]

theorem cover_eq_sourceCover {n : ℕ} [NeZero n] (c : CoverSystem n) :
    cover c=sourceCover (fun d => some (ZMod.castHom d.dvd (ZMod d.val) (c d))) := by
  classical
  rfl

/-- The finite search used in Lean is exactly the source maximum, not
just an upper bound for it. -/
theorem coveringNumber_is_source_maximum (n : ℕ) [NeZero n] :
    (∀ a : SourceChoices n, (sourceCover a).card≤coveringNumber n) ∧
    ∃ a : SourceChoices n, (sourceCover a).card=coveringNumber n := by
  classical
  constructor
  · intro a
    obtain ⟨b,hb⟩ := sourceCover_eq_optionalCover a
    rw [hb]
    exact (Finset.card_le_card (optionalCover_subset_total b)).trans (cover_card_le_coveringNumber _)
  · obtain ⟨c,_,hc⟩ := Finset.exists_mem_eq_sup
      (univ : Finset (CoverSystem n)) (Finset.univ_nonempty_iff.mpr ⟨fun _ => 0⟩)
      (fun b => (cover b).card)
    refine ⟨fun d => some (ZMod.castHom d.dvd (ZMod d.val) (c d)),?_⟩
    rw [← cover_eq_sourceCover,← hc]
    rfl

#print axioms coveringNumber_is_source_maximum

end
end McNewSetty
