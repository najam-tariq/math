module

public import Witness.BinarySixImageRows
public import Witness.BinarySixCompanion
public import Witness.BinarySixGenerators
public import Witness.BinarySixRepetition
public import Witness.ProjectiveBinaryFiveOuter

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple

open BinarySixGeneratorRows BinarySixOrbitRows BinarySixSinger BinarySixBlock

private theorem movePow {G : Type*} [Group G] (f : MulAut G)
    (x y : G) (n : ℕ) (h : f x=y) : y^n=1 ↔ x^n=1 := by
  constructor
  · intro he
    apply f.injective
    rw [map_one,map_pow,h,he]
  · intro he
    rw [← h,← map_pow,he,map_one]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- All generator images lie in two simultaneous inner conjugacy classes. -/
theorem binarySix_pair_forms (f : MulAut (BinarySL 6)) :
    ∃ (j : Fin 2) (s : BinarySL 6),
      (MulAut.conj s * f) A = first j ∧ (MulAut.conj s * f) B = second j := by
  obtain ⟨h31,hne,h15,h3,h5,h21,h3',h7⟩ := generator_relations
  have hf31 : (f A)^31=1 := by simpa only [map_pow,map_one] using congrArg f h31
  have hfne : f A ≠ 1 := fun h => hne (f.injective (h.trans (map_one f).symm))
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  obtain ⟨a,t,ht⟩ := block_companion_of_order (f A) (orderOf_eq_prime hf31 hfne)
  let φ : MulAut (BinarySL 6) := MulAut.conj t⁻¹ * f
  have ha : φ A = blockCompanion a := by
    simpa [φ,MulAut.mul_apply,MulAut.conj_apply] using ht
  let C := blockCompanion a
  let D := φ B
  have hc31 : C^31=1 := by simpa only [C,map_pow,map_one,ha] using congrArg φ h31
  have hRank := binarySix_automorphism_topRight_rankOne (φ * MulAut.conj exchange)
  have hEqB : (φ*MulAut.conj exchange) binarySixTopRight.val = D := by
    change φ (MulAut.conj exchange binarySixTopRight.val)=φ B
    exact congrArg (fun x : BinarySL 6 => φ x) B_conj
  rw [hEqB] at hRank
  have hm1 : φ (A*B)=C*D := by simp only [C,D,map_mul,ha]
  have hm4 : φ (A^4*B)=C^4*D := by simp only [C,D,map_mul,map_pow,ha]
  obtain ⟨j,n,hA,hB⟩ := binarySix_normalized_pair a D hc31 hRank
    ((movePow φ _ _ _ hm1).mpr h15) (mt (movePow φ _ _ _ hm1).mp h3)
    (mt (movePow φ _ _ _ hm1).mp h5) ((movePow φ _ _ _ hm4).mpr h21)
    (mt (movePow φ _ _ _ hm4).mp h3') (mt (movePow φ _ _ _ hm4).mp h7)
  let u := (first j)^n.val
  have hφ : MulAut.conj (u⁻¹*t⁻¹)*f = MulAut.conj u⁻¹ * φ := by simp [φ,map_mul,mul_assoc]
  refine ⟨j,u⁻¹*t⁻¹,?_,?_⟩
  · rw [hφ,MulAut.mul_apply,ha,hA,MulAut.conj_apply]
    have hc : Commute u (first j) := (Commute.refl (first j)).pow_left n.val
    rw [inv_inv,hc.inv_left.eq,mul_assoc,inv_mul_cancel,mul_one]
  · rw [hφ,MulAut.mul_apply,show φ B=D by rfl,hB]
    change (MulAut.conj u⁻¹) ((MulAut.conj u) (second j)) = second j
    rw [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one]
    rfl

theorem binarySix_outer_card_dvd_two : Nat.card (OuterAut (BinarySL 6)) ∣ 2 :=
  small_outer_of_pair_forms A B
    (fun f g ha hb => MulEquiv.toMonoidHom_injective
      (binarySix_hom_ext_of_pair f.toMonoidHom g.toMonoidHom ha hb))
    first second binarySix_pair_forms

private theorem transpose_twice (g : BinarySL 6) : g.transpose.transpose=g :=
  Subtype.ext (Matrix.transpose_transpose g.val)

private theorem transpose_product (g h : BinarySL 6) :
    (g*h).transpose=h.transpose*g.transpose := Subtype.ext (Matrix.transpose_mul _ _)

def binarySixGraph : MulAut (BinarySL 6) where
  toFun g := g⁻¹.transpose
  invFun g := g.transpose⁻¹
  left_inv g := by dsimp only; rw [transpose_twice,inv_inv]
  right_inv g := by dsimp only; rw [inv_inv,transpose_twice]
  map_mul' g h := by rw [_root_.mul_inv_rev,transpose_product]

private theorem trace_conj (g x : BinarySL 6) : (MulAut.conj g x).val.trace=x.val.trace := by
  change (g.val*x.val*(g⁻¹).val).trace=x.val.trace
  rw [Matrix.trace_mul_cycle]
  change ((g⁻¹*g*x).val : BinarySixBits.Mat).trace=x.val.trace
  rw [inv_mul_cancel,one_mul]

set_option maxRecDepth 20000 in
theorem binarySix_graph_not_inner : binarySixGraph ∉ innerAut (BinarySL 6) := by
  rintro ⟨g,hg⟩
  have he := congrArg (fun f : MulAut (BinarySL 6) => (f A).val.trace) hg
  change (MulAut.conj g A).val.trace = (binarySixGraph A).val.trace at he
  rw [trace_conj] at he
  exact (by decide +kernel : A.val.trace ≠ (binarySixGraph A).val.trace) he

theorem pslBinarySix_outer_card : Nat.card (OuterAut (PSL(6,ZMod 2))) = 2 := by
  rw [Nat.card_congr (outerAutCongr (binaryPslEquivSL (by decide : (6:ℕ)≠0))).toEquiv]
  rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp binarySix_outer_card_dvd_two with he | he
  · let q := QuotientGroup.mk' (innerAut (BinarySL 6))
    have hsub : Subsingleton (OuterAut (BinarySL 6)) := (Nat.card_eq_one_iff_unique.mp he).1
    exact (binarySix_graph_not_inner
      ((QuotientGroup.eq_one_iff _).mp (hsub.elim (q binarySixGraph) 1))).elim
  · exact he

/-- Every finite almost-simple extension with the actual PSL₅(2) socle
obeys coset-index repetition, with no assumed outer-order bound. -/
theorem pslBinarySix_almostSimple_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(6,ZMod 2))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) : CosetIndexRepetition G := by
  apply binarySix_extension_of_identification N e
  have hOut : Nat.card (OuterAut N)=2 := (Nat.card_congr (outerAutCongr e).toEquiv).trans
    pslBinarySix_outer_card
  exact hOut ▸ quotient_card_dvd_outer N hC

#print axioms binarySix_pair_forms
#print axioms binarySix_graph_not_inner
#print axioms pslBinarySix_outer_card
#print axioms pslBinarySix_almostSimple_extension
end HS.AlmostSimple
