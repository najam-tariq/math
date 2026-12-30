module

public import Witness.SymplecticCoordinates
public import Witness.AlmostSimpleBridge
public import Witness.ClassicalSweep

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section


abbrev PSp (d : ℕ) := Sym d ⧸ Subgroup.center (Sym d)

def projectiveEquiv (d : ℕ) : PSp d ≃* sp (standard d) := by
  have hc : Subgroup.center (Sym d)=⊥ := by
    apply bot_unique
    intro g hg
    let h := Subgroup.centerCongr (coordinates d).symm ⟨g,hg⟩
    have he : (coordinates d).symm g ∈ Subgroup.center (sp (standard d)) := h.property
    rw [center_eq_bot,Subgroup.mem_bot] at he
    exact Subgroup.mem_bot.mpr ((coordinates d).symm.injective (he.trans (map_one _).symm))
  exact ((QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot).trans
    (coordinates d).symm

variable {d : ℕ}

theorem psp_simple (hd : 3≤d) : IsSimpleGroup (PSp d) := by
  letI := simple (standard d) hd (coords_card d)
  exact (projectiveEquiv d).isSimpleGroup

theorem psp_repetition (hd : 3≤d) : CosetIndexRepetition (PSp d) :=
  cosetIndexRepetition_of_mulEquiv (projectiveEquiv d).symm
    (repetition (standard d) hd (coords_card d))

theorem psp_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSp d) (hd : 3≤d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G :=
  extension (standard d) N (e.trans (projectiveEquiv d)) hd (coords_card d) hC

/-- Theorem 1, all projective symplectic socles over the binary field
of natural dimension at least six. -/
theorem psp_interval {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hna : ∃ x y : S, x*y≠y*x) (H : Subgroup (MulAut S)) (hH : innerAut S ≤ H)
    (e : S ≃* PSp d) (hd : 3≤d) : CosetIndexRepetition H := by
  letI : Finite (MulAut S) := Finite.of_injective (fun f : MulAut S => (f : S→S)) DFunLike.coe_injective
  apply FieldGeometry.between_automorphisms H hH (FieldGeometry.conj_faithful hna)
  intro N hN i hC
  exact psp_extension N (i.trans e) hd hC

#print axioms projectiveEquiv
#print axioms psp_simple
#print axioms psp_repetition
#print axioms psp_extension
#print axioms psp_interval

end
end HS.AlmostSimple.BinarySp
