module

public import Witness.BinaryFourLifts

@[expose] public section

open Matrix Equiv
open scoped MatrixGroups
namespace HS.AlmostSimple.BinaryFour

open BinaryRankOne BinaryGeometry

variable {g h : S} {p q : Alt}

theorem Lifts.mul (hg : Lifts g p) (hh : Lifts h q) : Lifts (g*h) (p*q) := by
  intro x b
  obtain ⟨c,hc⟩ := hh x b
  obtain ⟨d,hd⟩ := hg (h.val *ᵥ x) c
  refine ⟨d,fun a => ?_⟩
  change p.val (q.val (label x b a)) = label ((g.val*h.val) *ᵥ x) d (p.val (q.val a))
  rw [hc,hd,Matrix.mulVec_mulVec]

theorem lift_one : Lifts 1 1 := by
  intro x b
  refine ⟨b,fun a => ?_⟩
  change label x b a = label ((1:Mat 4) *ᵥ x) b a
  rw [Matrix.one_mulVec]

theorem Lifts.pow (hg : Lifts g p) (k : ℕ) : Lifts (g^k) (p^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact lift_one
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul hg

theorem Lifts.inv (hg : Lifts g p) : Lifts g⁻¹ p⁻¹ := by
  let k := Nat.card (S × Alt)-1
  have he : (g,p)^k=(g,p)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,show k+1=Nat.card (S × Alt) from Nat.sub_add_cancel Nat.card_pos]
    exact pow_card_eq_one'
  have h1 : g^k=g⁻¹ := congrArg Prod.fst he
  have h2 : p^k=p⁻¹ := congrArg Prod.snd he
  rw [←h1,←h2]
  exact hg.pow k

theorem Lifts.trivial (hg : Lifts g 1) : g=1 := by
  have fixe (x : Space) : g.val *ᵥ x=x := by
    symm
    apply label_injective
    intro b a
    obtain ⟨c,hc⟩ := hg x b
    change ∀ z, label x b z=label (g.val *ᵥ x) c z at hc
    have h0 := hc 0
    rw [label_zero,label_zero] at h0
    subst c
    exact hc a
  apply Subtype.ext
  change g.val = (1:Mat 4)
  ext i j
  have he : g.val *ᵥ Pi.single j 1 = (1:Mat 4) *ᵥ Pi.single j 1 := by
    rw [Matrix.one_mulVec,fixe]
  rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at he
  exact congrFun he i

theorem Lifts.unique (hg : Lifts g p) (hh : Lifts h p) : g=h := by
  have ht : Lifts (g*h⁻¹) (p*p⁻¹) := Lifts.mul hg (Lifts.inv hh)
  have he : Lifts (g*h⁻¹) 1 := (mul_inv_cancel p) ▸ ht
  exact (mul_inv_eq_one (a:=g) (b:=h)).mp (Lifts.trivial he)

def domain : Subgroup S where
  carrier := {g | ∃ p, Lifts g p}
  one_mem' := ⟨1,lift_one⟩
  mul_mem' := by
    rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p*q,hp.mul hq⟩
  inv_mem' := by
    rintro a ⟨p,hp⟩
    exact ⟨p⁻¹,hp.inv⟩

theorem lift_exists (g : S) : ∃ p, Lifts g p := by
  have ht : domain=⊤ := by
    apply binarySl_eq_top_of_transvections
    rintro ⟨i,j,hij,c⟩
    rcases vec_bits c with rfl | rfl
    · have hz : binaryTransvection ⟨i,j,hij,0⟩ = 1 := Subtype.ext (Matrix.transvection_zero i j)
      rw [hz]
      exact domain.one_mem
    · exact ⟨even i j,gen_lifts i j hij⟩
  change g∈domain
  rw [ht]
  exact Subgroup.mem_top _

theorem card_eq : Nat.card S=Nat.card Alt := by
  rw [binarySl_card,nat_card_alternatingGroup,Nat.card_fin]
  decide +kernel

noncomputable def exceptional : S ≃* Alt := by
  choose f hf using lift_exists
  have hi : Function.Injective f := by
    intro g h he
    exact (hf g).unique (he.symm ▸ hf h : Lifts h (f g))
  have hb := (Nat.bijective_iff_injective_and_card f).mpr ⟨hi,card_eq⟩
  refine { Equiv.ofBijective f hb with map_mul' := ?_ }
  intro g h
  change f (g*h)=f g*f h
  obtain ⟨x,hx⟩ := hb.2 (f g*f h)
  have he : Lifts x (f g*f h) := hx ▸ hf x
  rw [← (he.unique ((hf g).mul (hf h)))]
  exact hx

noncomputable def pslEquivAlt : PSL(4,ZMod 2) ≃* alternatingGroup (Fin 8) :=
  (binaryPslEquivSL (by decide)).trans exceptional

theorem binary_four_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (e : N ≃* PSL(4,ZMod 2))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G :=
  alternating_extension_of_socle_all (n:=8) (by decide) N (e.trans pslEquivAlt) hC

#print axioms Lifts.unique
#print axioms lift_exists
#print axioms pslEquivAlt
#print axioms binary_four_extension

end HS.AlmostSimple.BinaryFour
