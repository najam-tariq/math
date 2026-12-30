module

public import Witness.ProjectiveBinaryFiveImageRows
public import Witness.ProjectiveBinaryFiveGenerators
public import Witness.ProjectiveBinaryFiveRepetition
public import Witness.ProjectiveThreeTwoOuter

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple

open BinaryFiveGeneratorRows BinaryFiveOrbitRows

private theorem movePow {G : Type*} [Group G] (f : MulAut G)
    (x y : G) (n : ℕ) (h : f x=y) : y^n=1 ↔ x^n=1 := by
  constructor
  · intro he
    apply f.injective
    rw [map_one,map_pow,h,he]
  · intro he
    rw [← h,← map_pow,he,map_one]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- All generator images lie in two simultaneous inner conjugacy classes. -/
theorem binaryFive_pair_forms (f : MulAut (BinarySL 5)) :
    ∃ (j : Fin 2) (s : BinarySL 5),
      (MulAut.conj s * f) A = first j ∧ (MulAut.conj s * f) B = second j := by
  obtain ⟨h31,hne,h6,h2,h3,h15,h3',h5⟩ := generator_relations
  have hf31 : (f A)^31=1 := by simpa only [map_pow,map_one] using congrArg f h31
  have hfne : f A ≠ 1 := fun h => hne (f.injective (h.trans (map_one f).symm))
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  obtain ⟨a,t,ht⟩ := binaryFive_companion_of_order (f A) (orderOf_eq_prime hf31 hfne)
  let φ : MulAut (BinarySL 5) := MulAut.conj t⁻¹ * f
  have ha : φ A = binaryFiveCompanion a := by
    simpa [φ,MulAut.mul_apply,MulAut.conj_apply] using ht
  let C := binaryFiveCompanion a
  let D := φ B
  have hc31 : C^31=1 := by simpa only [C,map_pow,map_one,ha] using congrArg φ h31
  have hRank := binaryFive_automorphism_topRight_rankOne φ
  have hm1 : φ (A*B)=C*D := by simp only [C,D,map_mul,ha]
  have hm4 : φ (A^4*B)=C^4*D := by simp only [C,D,map_mul,map_pow,ha]
  obtain ⟨j,n,hA,hB⟩ := binaryFive_normalized_pair a D hc31 hRank
    ((movePow φ _ _ _ hm1).mpr h6) (mt (movePow φ _ _ _ hm1).mp h2)
    (mt (movePow φ _ _ _ hm1).mp h3) ((movePow φ _ _ _ hm4).mpr h15)
    (mt (movePow φ _ _ _ hm4).mp h3') (mt (movePow φ _ _ _ hm4).mp h5)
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

theorem small_outer_of_pair_forms {G : Type*} [Group G] (a b : G)
    (hext : ∀ (f g : MulAut G), f a=g a → f b=g b → f=g)
    (first second : Fin 2 → G)
    (h : ∀ f : MulAut G, ∃ (i : Fin 2) (s : G),
      (MulAut.conj s*f) a=first i ∧ (MulAut.conj s*f) b=second i) :
    Nat.card (OuterAut G) ∣ 2 := by
  classical
  let q := QuotientGroup.mk' (innerAut G)
  have hSurj : Function.Surjective q := QuotientGroup.mk'_surjective _
  choose rep hrep using hSurj
  choose k s hA hB using h
  have hTrivial (x : G) : q (MulAut.conj x)=1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
  let code (x : OuterAut G) : Fin 2 := k (rep x)
  have hi : Function.Injective code := by
    intro x y hxy
    have he : MulAut.conj (s (rep x))*rep x = MulAut.conj (s (rep y))*rep y :=
      hext _ _ ((hA _).trans ((congrArg first hxy).trans (hA _).symm))
        ((hB _).trans ((congrArg second hxy).trans (hB _).symm))
    exact (hrep x).symm.trans ((show q (rep x) = q (rep y) by
      simpa only [map_mul,hTrivial,one_mul] using congrArg q he).trans (hrep y))
  letI : Finite (OuterAut G) := Finite.of_injective code hi
  have hl := Nat.card_le_card_of_injective code hi
  rw [Nat.card_fin] at hl
  have hp : 0<Nat.card (OuterAut G) := Nat.card_pos
  have hc : Nat.card (OuterAut G)=1 ∨ Nat.card (OuterAut G)=2 := by omega
  rcases hc with h₁ | h₂
  · simpa only [h₁] using (one_dvd (2:ℕ))
  · simpa only [h₂] using (dvd_refl (2:ℕ))

theorem binaryFive_outer_card_dvd_two : Nat.card (OuterAut (BinarySL 5)) ∣ 2 :=
  small_outer_of_pair_forms A B
    (fun f g ha hb => MulEquiv.toMonoidHom_injective
      (binaryFive_hom_ext_of_pair f.toMonoidHom g.toMonoidHom ha hb))
    first second binaryFive_pair_forms

private theorem transpose_twice (g : BinarySL 5) : g.transpose.transpose=g :=
  Subtype.ext (Matrix.transpose_transpose g.val)

private theorem transpose_product (g h : BinarySL 5) :
    (g*h).transpose=h.transpose*g.transpose := Subtype.ext (Matrix.transpose_mul _ _)

def binaryFiveGraph : MulAut (BinarySL 5) where
  toFun g := g⁻¹.transpose
  invFun g := g.transpose⁻¹
  left_inv g := by dsimp only; rw [transpose_twice,inv_inv]
  right_inv g := by dsimp only; rw [inv_inv,transpose_twice]
  map_mul' g h := by rw [_root_.mul_inv_rev,transpose_product]

private theorem trace_conj (g x : BinarySL 5) : (MulAut.conj g x).val.trace=x.val.trace := by
  change (g.val*x.val*(g⁻¹).val).trace=x.val.trace
  rw [Matrix.trace_mul_cycle]
  change ((g⁻¹*g*x).val : BinaryFiveBits.Mat).trace=x.val.trace
  rw [inv_mul_cancel,one_mul]

set_option maxRecDepth 20000 in
theorem binaryFive_graph_not_inner : binaryFiveGraph ∉ innerAut (BinarySL 5) := by
  rintro ⟨g,hg⟩
  have he := congrArg (fun f : MulAut (BinarySL 5) => (f A).val.trace) hg
  change (MulAut.conj g A).val.trace = (binaryFiveGraph A).val.trace at he
  rw [trace_conj] at he
  exact (by decide +kernel : A.val.trace ≠ (binaryFiveGraph A).val.trace) he

theorem pslBinaryFive_outer_card : Nat.card (OuterAut (PSL(5,ZMod 2))) = 2 := by
  rw [Nat.card_congr (outerAutCongr (binaryPslEquivSL (by decide : (5:ℕ)≠0))).toEquiv]
  rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp binaryFive_outer_card_dvd_two with he | he
  · let q := QuotientGroup.mk' (innerAut (BinarySL 5))
    have hsub : Subsingleton (OuterAut (BinarySL 5)) := (Nat.card_eq_one_iff_unique.mp he).1
    exact (binaryFive_graph_not_inner
      ((QuotientGroup.eq_one_iff _).mp (hsub.elim (q binaryFiveGraph) 1))).elim
  · exact he

/-- Every finite almost-simple extension with the actual PSL₅(2) socle
obeys coset-index repetition, with no assumed outer-order bound. -/
theorem pslBinaryFive_almostSimple_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(5,ZMod 2))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) : CosetIndexRepetition G := by
  apply binaryFive_extension_of_identification N e
  have hOut : Nat.card (OuterAut N)=2 := (Nat.card_congr (outerAutCongr e).toEquiv).trans
    pslBinaryFive_outer_card
  exact hOut ▸ quotient_card_dvd_outer N hC

#print axioms binaryFive_pair_forms
#print axioms binaryFive_graph_not_inner
#print axioms pslBinaryFive_outer_card
#print axioms pslBinaryFive_almostSimple_extension
end HS.AlmostSimple
