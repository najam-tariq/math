module

public import Witness.ProjectiveAll

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

variable {S : Type} [Group S]

theorem conj_faithful [IsSimpleGroup S] (hna : ∃ x y : S, x*y≠y*x) :
    Function.Injective (MulAut.conj : S →* MulAut S) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rcases (inferInstance : (MulAut.conj : S →* MulAut S).ker.Normal).eq_bot_or_eq_top with h|h
  · exact h
  obtain ⟨x,y,hxy⟩ := hna
  have hx : x∈(MulAut.conj : S →* MulAut S).ker := h.symm ▸ Subgroup.mem_top _
  have he := congrArg (fun g : MulAut S => g y) (show MulAut.conj x=1 from hx)
  exact (hxy (mul_inv_eq_iff_eq_mul.mp he)).elim

theorem between_automorphisms (H : Subgroup (MulAut S))
    (hH : innerAut S ≤ H) (hi : Function.Injective (MulAut.conj : S →* MulAut S))
    (h : ∀ (N : Subgroup H) [N.Normal], (N ≃* S) →
      (∀ g : H, (∀ a : N, Commute g (a:H)) → g=1) → CosetIndexRepetition H) :
    CosetIndexRepetition H := by
  let N := (innerAut S).comap H.subtype
  let F : S →* N := {
    toFun x := ⟨⟨MulAut.conj x,hH ⟨x,rfl⟩⟩,⟨x,rfl⟩⟩
    map_one' := Subtype.ext (Subtype.ext (map_one MulAut.conj))
    map_mul' x y := Subtype.ext (Subtype.ext (map_mul MulAut.conj x y)) }
  have hF : Function.Bijective F := by
    refine ⟨fun x y hxy => hi (congrArg (fun z : N => z.val.val) hxy),?_⟩
    intro z
    obtain ⟨x,hx⟩ := z.property
    exact ⟨x,Subtype.ext (Subtype.ext hx)⟩
  apply h N (MulEquiv.ofBijective F hF).symm
  intro g hg
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  apply hi
  have hc : g.val*MulAut.conj x=MulAut.conj x*g.val :=
    congrArg H.subtype (hg (F x)).eq
  change MulAut.conj (g.val x)=MulAut.conj x
  refine mul_right_cancel (show MulAut.conj (g.val x)*g.val=MulAut.conj x*g.val from ?_)
  rw [←hc]
  ext y
  simp [MulAut.mul_apply,MulAut.conj_apply]

/-- The projective linear branch of Theorem 1 with its literal
intermediate subgroup and an arbitrary identification of S. -/
theorem projective_interval [Finite S] [IsSimpleGroup S] [Finite K]
    (hna : ∃ x y : S, x*y≠y*x) (H : Subgroup (MulAut S)) (hH : innerAut S ≤ H)
    (e : S ≃* PSL(n,K)) (hn : 3≤n ∨ (n=2 ∧ 3<Nat.card K)) : CosetIndexRepetition H := by
  letI : Finite (MulAut S) := Finite.of_injective (fun f : MulAut S => (f : S→S)) DFunLike.coe_injective
  apply between_automorphisms H hH (conj_faithful hna)
  intro N hN i hC
  exact all_projective_socle N (i.trans e) hn hC

theorem alternating_interval [Finite S] [IsSimpleGroup S]
    (hna : ∃ x y : S, x*y≠y*x) (H : Subgroup (MulAut S)) (hH : innerAut S ≤ H)
    (e : S ≃* alternatingGroup (Fin n)) (hn : 5≤n) : CosetIndexRepetition H := by
  letI : Finite (MulAut S) := Finite.of_injective (fun f : MulAut S => (f : S→S)) DFunLike.coe_injective
  apply between_automorphisms H hH (conj_faithful hna)
  intro N hN i hC
  exact alternating_extension_of_socle_all hn N (i.trans e) hC

open ProjectiveFull

theorem pgl_all [Finite K] (hn : 3≤n) : CosetIndexRepetition (PGL(n,K)) := by
  letI : NeZero n := ⟨by omega⟩
  letI : Finite (PGL(n,K)) := Finite.of_surjective ProjGenLinGroup.mk ProjGenLinGroup.mk_surjective
  apply higher_projective_socle (detClass K n).ker specialEquiv hn
  intro g hg
  apply fixes_trivial hn
  intro i j hij
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective g
  let t := elementary i j hij (1:K)
  have ht : fromSL K n t ∈ (detClass K n).ker := by
    rw [←ProjectiveFull.image]
    exact ⟨t,rfl⟩
  have he := (hg ⟨fromSL K n t,ht⟩).eq
  change ProjGenLinGroup.mk g * fromSL K n t=fromSL K n t * ProjGenLinGroup.mk g at he
  have hc : fromSL K n (convert g t)=fromSL K n t := by
    unfold fromSL
    rw [MonoidHom.comp_apply,convert_gl,MulAut.conj_apply,map_mul,map_mul,map_inv]
    change ProjGenLinGroup.mk g * fromSL K n t * (ProjGenLinGroup.mk g)⁻¹=fromSL K n t
    rw [he,mul_inv_cancel_right]
  change project n (convert g t)=project n t
  apply mul_inv_eq_one.mp
  rw [←map_inv,←map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [←sl_kernel,MonoidHom.mem_ker,map_mul,map_inv,hc,mul_inv_cancel]

#print axioms between_automorphisms
#print axioms projective_interval
#print axioms alternating_interval
#print axioms pgl_all

end HS.AlmostSimple.FieldGeometry
