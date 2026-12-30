module

public import Witness.AlternatingGeneralOuter
public import Witness.ClassicalSweep

@[expose] public section

namespace HS.AlmostSimple

open Equiv

private def transportAutomorphism {S T : Type*} [Group S] [Group T] (e : S ≃* T) :
    MulAut S ≃* MulAut T where
  toFun f := e.symm.trans (f.trans e)
  invFun f := e.trans (f.trans e.symm)
  left_inv f := by apply MulEquiv.ext; intro x; simp
  right_inv f := by apply MulEquiv.ext; intro x; simp
  map_mul' f g := by apply MulEquiv.ext; intro x; simp [MulAut.mul_apply]

/-- Above degree six the actual self-centralizing alternating
extensions are just the alternating and symmetric groups, up to
isomorphism. No classification of finite simple groups is an input
to this reduction. -/
theorem alternating_socle_iso_either {G α : Type*} [Group G] [Finite G]
    [Fintype α] [DecidableEq α] (hn : 7 ≤ Fintype.card α)
    (N : Subgroup G) [N.Normal] (e : N ≃* alternatingGroup α)
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) :
    Nonempty (G ≃* alternatingGroup α) ∨ Nonempty (G ≃* Perm α) := by
  let S := alternatingGroup α
  let E := symmetricAlternatingAutEquiv hn
  let tr := transportAutomorphism e
  let φ : G →* Perm α := E.symm.toMonoidHom.comp (tr.toMonoidHom.comp MulAut.conjNormal)
  have hf : Function.Injective φ :=
    E.symm.injective.comp (tr.injective.comp (conjNormal_injective N hC))
  have hs : S ≤ φ.range := by
    intro x hx
    let s : S := ⟨x,hx⟩
    let u := e.symm s
    refine ⟨(u:G), ?_⟩
    apply E.injective
    change E (E.symm (tr ((MulAut.conjNormal : G →* MulAut N) u))) =
      (MulAut.conjNormal : Perm α →* MulAut S) x
    have he : e u = s := e.apply_symm_apply s
    rw [E.apply_symm_apply, conjNormal_on_socle N u, show x = ((e u : S) : Perm α)
      from congrArg Subtype.val he.symm, conjNormal_on_socle S (e u)]
    apply MulEquiv.ext
    intro y
    change e (u * e.symm y * u⁻¹) = e u * y * (e u)⁻¹
    simp
  haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hS : S.index = 2 := alternatingGroup.index_eq_two
  have hd : φ.range.index ∣ 2 := hS ▸ Subgroup.index_dvd_of_le hs
  let hRange : G ≃* φ.range := MonoidHom.ofInjective hf
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
  · right
    exact ⟨hRange.trans ((MulEquiv.subgroupCongr (Subgroup.index_eq_one.mp h1)).trans
      Subgroup.topEquiv)⟩
  · left
    have hc : Nat.card φ.range = Nat.card S := by
      apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
      calc
        _ = Nat.card (Perm α) := h2 ▸ φ.range.card_mul_index
        _ = _ := hS ▸ S.card_mul_index.symm
    have he : S = φ.range := Subgroup.eq_of_le_of_card_ge hs hc.le
    exact ⟨hRange.trans (MulEquiv.subgroupCongr he.symm)⟩

/-- This specializes the almost-simple assertion to the two literal
alternating/symmetric conclusions, whose all-degree order estimates
are separate inputs. -/
theorem alternating_socle_repetition_from_two_cases {G α : Type} [Group G] [Finite G]
    [Fintype α] [DecidableEq α] (hn : 7 ≤ Fintype.card α)
    (N : Subgroup G) [N.Normal] (e : N ≃* alternatingGroup α)
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1)
    (hA : CosetIndexRepetition (alternatingGroup α))
    (hS : CosetIndexRepetition (Perm α)) : CosetIndexRepetition G := by
  rcases alternating_socle_iso_either hn N e hC with h | h
  · obtain ⟨f⟩ := h
    exact cosetIndexRepetition_of_mulEquiv f.symm hA
  · obtain ⟨f⟩ := h
    exact cosetIndexRepetition_of_mulEquiv f.symm hS

#print axioms alternating_socle_iso_either
#print axioms alternating_socle_repetition_from_two_cases

end HS.AlmostSimple
