module

public import Witness.BinaryDualFrame
public import Witness.AlternatingSixOuter

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise
namespace HS.AlmostSimple.BinaryGeometry

open BinaryRankOne
variable {n : ℕ}

theorem DualFrame.inner {f : MulAut (BinarySL n)} {a b : Fin n → V n}
    (h : DualFrame f a b) : f∈innerAut (BinarySL n) := by
  obtain ⟨g,hg,hi⟩ := h.matrix
  have he (i j : Fin n) (hij : i≠j) : MulAut.conj g (gen i j hij)=f (gen i j hij) := by
    apply Subtype.ext
    change g.val*(1+single i j 1)*(g⁻¹).val=(f (gen i j hij)).val
    rw [(h.action i j hij).value,T,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,raw_mul_inv,
      Matrix.single_eq_single_vecMulVec_single,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
      Matrix.mulVec_single_one,Matrix.single_one_vecMul,
      show g.val.col i=a i from funext fun k => hg k i,
      show (g⁻¹).val.row j=b j from funext (hi j)]
  refine ⟨g,?_⟩
  let L := (MulAut.conj g).toMonoidHom.eqLocus f.toMonoidHom
  have ht : L=⊤ := by
    apply binarySl_eq_top_of_transvections
    rintro ⟨i,j,hij,c⟩
    rcases vec_bits c with h0|h1
    · subst c
      rw [show binaryTransvection ⟨i,j,hij,(0:K)⟩=1 from Subtype.ext (Matrix.transvection_zero i j)]
      exact L.one_mem
    · subst c; exact he i j hij
  apply MulEquiv.ext
  intro x
  change x∈L
  rw [ht]
  exact Subgroup.mem_top _

theorem inner_or_graph (hn : 3≤n) (f : MulAut (BinarySL n)) :
    f∈innerAut (BinarySL n) ∨ f*graph n∈innerAut (BinarySL n) := by
  obtain ⟨u,v,h⟩ := label_exists hn f
  rcases h.orient_or_swap hn with hr|hr
  · obtain ⟨a,b,hf⟩ := h.frame hn hr
    exact Or.inl hf.inner
  · obtain ⟨a,b,hf⟩ := h.swap.frame hn hr
    exact Or.inr hf.inner

theorem graph_not_inner (hn : 3≤n) : graph n∉innerAut (BinarySL n) := by
  rintro ⟨g,he⟩
  have hz : g.val=0 := by
    ext l i
    obtain ⟨j,hij,hlj⟩ := third hn i l
    have h : MulAut.conj g (gen i j hij)=gen j i hij.symm := by
      rw [he,graph_gen]
    rw [MulAut.conj_apply] at h
    have hh : g*gen i j hij=gen j i hij.symm*g :=
      (mul_inv_eq_iff_eq_mul.mp h)
    have heq := congrArg Subtype.val hh
    change g.val*(1+single i j 1)=(1+single j i 1)*g.val at heq
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul] at heq
    have hc := congrArg (fun M : Mat n => M l j) (add_left_cancel heq)
    try dsimp only at hc
    rw [Matrix.mul_single_apply_same,Matrix.single_mul_apply_of_ne (h:=hlj),mul_one] at hc
    exact hc
  have hm := raw_mul_inv g
  rw [hz,Matrix.zero_mul] at hm
  have heq := congrArg (fun M : Mat n => M (lo hn) (lo hn)) hm
  simp at heq

theorem binary_outer_card (hn : 3≤n) : Nat.card (OuterAut (BinarySL n))=2 := by
  classical
  let q := QuotientGroup.mk' (innerAut (BinarySL n))
  let e : Bool → OuterAut (BinarySL n) := fun b => if b then (q (graph n))⁻¹ else 1
  have hne : q (graph n)≠1 := fun h => graph_not_inner hn ((QuotientGroup.eq_one_iff _).mp h)
  have hi : Function.Injective e := by
    intro x y h
    cases x <;> cases y
    · rfl
    · exact False.elim (hne (inv_eq_one.mp (show (q (graph n))⁻¹=1 from h.symm)))
    · exact False.elim (hne (inv_eq_one.mp (show (q (graph n))⁻¹=1 from h)))
    · rfl
  have hs : Function.Surjective e := by
    intro x
    obtain ⟨f,rfl⟩ := (show Function.Surjective q from QuotientGroup.mk'_surjective _) x
    rcases inner_or_graph hn f with h|h
    · exact ⟨false,((QuotientGroup.eq_one_iff _).mpr h).symm⟩
    · have he : q (f*graph n)=1 := (QuotientGroup.eq_one_iff _).mpr h
      rw [map_mul] at he
      exact ⟨true,(eq_inv_of_mul_eq_one_left he).symm⟩
  rw [←Nat.card_congr (Equiv.ofBijective e ⟨hi,hs⟩)]
  rw [Nat.card_eq_fintype_card]; decide

theorem psl_binary_outer_card (hn : 3≤n) : Nat.card (OuterAut (PSL(n,ZMod 2)))=2 := by
  rw [Nat.card_congr (outerAutCongr (binaryPslEquivSL (by omega : n≠0))).toEquiv]
  exact binary_outer_card hn

#print axioms DualFrame.inner
#print axioms inner_or_graph
#print axioms graph_not_inner
#print axioms psl_binary_outer_card

end HS.AlmostSimple.BinaryGeometry
