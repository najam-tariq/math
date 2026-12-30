/- Frozen reference for family 061. Keep separate from the candidate import graph. -/
module

public import Bridge.Main
public import Witness.AlmostSimpleBridge

/-! The literal interval formulation of Theorem 1. No assumption on the
action of the intermediate group or on its subgroup indices is required. -/
public section
namespace HS.AlmostSimple

variable {S : Type} [Group S] [Finite S] [IsSimpleGroup S]

theorem theorem_one (hne : ∃ a b : S, a * b ≠ b * a)
    (G : Subgroup (MulAut S)) (hG : (MulAut.conj : S →* MulAut S).range ≤ G)
    (n : ℕ) (hn : 2 ≤ n) (H : Fin n → Subgroup G) (t : Fin n → G)
    (cover : ∀ x : G, ∃! i : Fin n, (t i)⁻¹ * x ∈ H i) :
    ∃ i j : Fin n, i ≠ j ∧ (H i).index = (H j).index := by
  have : Finite (MulAut S) :=
    Finite.of_injective (fun f : MulAut S => (f : S → S)) DFunLike.coe_injective
  suffices h : CosetIndexRepetition G from h n hn H t cover
  apply FieldGeometry.between_automorphisms G hG (FieldGeometry.conj_faithful hne)
  intro N hN e hc
  have : IsSimpleGroup N := e.isSimpleGroup
  apply restricted G
  refine ⟨N,hN,inferInstance,?_,hc⟩
  obtain ⟨a,b,hab⟩ := hne
  refine ⟨e.symm a,e.symm b,fun h => hab ?_⟩
  simpa using congrArg e h.eq

theorem theorem_one_right (hne : ∃ a b : S, a * b ≠ b * a)
    (G : Subgroup (MulAut S)) (hG : (MulAut.conj : S →* MulAut S).range ≤ G)
    (n : ℕ) (hn : 2 ≤ n) (H : Fin n → Subgroup G) (t : Fin n → G)
    (cover : ∀ x : G, ∃! i : Fin n, x * (t i)⁻¹ ∈ H i) :
    ∃ i j : Fin n, i ≠ j ∧ (H i).index = (H j).index := by
  apply theorem_one hne G hG n hn H (fun i => (t i)⁻¹)
  intro x
  have h := cover x⁻¹
  have hmem (i : Fin n) : (t i)⁻¹⁻¹ * x ∈ H i ↔ x⁻¹ * (t i)⁻¹ ∈ H i := by
    rw [← Subgroup.inv_mem_iff (H i) (x:=(t i)⁻¹⁻¹ * x),mul_inv_rev,inv_inv]
  exact (existsUnique_congr hmem).mpr h

#print axioms theorem_one
#print axioms theorem_one_right

end HS.AlmostSimple
