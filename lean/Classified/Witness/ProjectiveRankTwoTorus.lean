module

public import Witness.ProjectiveRankTwoOuter
public import Mathlib.FieldTheory.Finite.Extension

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.RankTwo

section Construction

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Finite K] [Finite L]

private noncomputable def normOne : Subgroup Lˣ := (Units.map (Algebra.norm K (S:=L))).ker

private theorem normOne_card (hL : Nat.card L = Nat.card K^2) :
    Nat.card (normOne K L) = Nat.card K + 1 := by
  let f := Units.map (Algebra.norm K (S:=L))
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (normOne K L)
  change Nat.card Lˣ = Nat.card (Lˣ ⧸ f.ker) * Nat.card (normOne K L) at h
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f
    (FiniteField.unitsMap_norm_surjective K L)).toEquiv,
    Nat.card_units,Nat.card_units,hL] at h
  let q := Nat.card K
  change q^2-1 = (q-1)*Nat.card (normOne K L) at h
  have hp : 0 < q-1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have hf : (q-1)*(q+1) = q^2-1 := by
    rw [Nat.sub_mul,one_mul,Nat.mul_add,mul_one,pow_two]
    omega
  exact Nat.eq_of_mul_eq_mul_left hp (h.symm.trans hf.symm)

/-- The norm-one units act by determinant-one matrices in a basis of the
quadratic extension. -/
private noncomputable def normOneSL (b : Module.Basis (Fin 2) K L) :
    normOne K L →* SL(2,K) where
  toFun u := ⟨Algebra.leftMulMatrix b ((u.val:Lˣ):L),by
    rw [← Algebra.norm_eq_matrix_det]
    exact congrArg (fun v : Kˣ => (v:K)) u.property⟩
  map_one' := Subtype.ext (map_one (Algebra.leftMulMatrix b))
  map_mul' u v := Subtype.ext (map_mul (Algebra.leftMulMatrix b) (u.val:L) (v.val:L))

omit [Finite K] [Finite L] in
private theorem normOneSL_injective (b : Module.Basis (Fin 2) K L) :
    Function.Injective (normOneSL K L b) := by
  intro u v h
  apply Subtype.ext
  apply Units.ext
  apply Algebra.leftMulMatrix_injective b
  exact congrArg Subtype.val h

omit [Finite K] [Finite L] in
/-- Every determinant-one scalar matrix comes from multiplication by the
corresponding element of the base field inside the extension. -/
private theorem center_le_normOne_range (b : Module.Basis (Fin 2) K L) :
    Subgroup.center (SL(2,K)) ≤ (normOneSL K L b).range := by
  intro g hg
  obtain ⟨a,ha,hm⟩ := (Matrix.SpecialLinearGroup.mem_center_iff (A:=g)).mp hg
  have ha0 : a ≠ 0 := by
    intro h
    have h' : a^2=1 := by simpa only [Fintype.card_fin] using ha
    simp [h] at h'
  let u : Lˣ := Units.mk0 (algebraMap K L a) (by simpa only [map_zero] using (algebraMap K L).injective.ne ha0)
  have hu : u ∈ normOne K L := by
    apply Units.ext
    change Algebra.norm K (algebraMap K L a) = 1
    rw [Algebra.norm_algebraMap_of_basis b]
    exact ha
  refine ⟨⟨u,hu⟩,Subtype.ext ?_⟩
  change Algebra.leftMulMatrix b (algebraMap K L a) = g.val
  rw [AlgHom.commutes]
  exact hm

end Construction

section FiniteField

variable {K : Type*} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]

/-- The norm-one torus of the quadratic extension gives an element of
order (q+1)/gcd(2,q-1) in the actual projective special linear group. -/
theorem exists_psl_order_nonsplit (hK : Nat.card K = p^f) :
    ∃ x : PSL(2,K), orderOf x = (Nat.card K+1)/(2:ℕ).gcd (Nat.card K-1) := by
  let L := FiniteField.Extension K p 2
  let b : Module.Basis (Fin 2) K L :=
    Module.finBasisOfFinrankEq K L (FiniteField.finrank_extension K p 2)
  let u := normOneSL K L b
  let v := (toProjective K).comp u
  have hmem (x : normOne K L) : x ∈ v.ker ↔ u x ∈ Subgroup.center (SL(2,K)) :=
    QuotientGroup.eq_one_iff (u x)
  let k : v.ker →* Subgroup.center (SL(2,K)) :=
    (u.comp v.ker.subtype).codRestrict _ (fun x => (hmem x.val).mp x.property)
  have hi : Function.Injective k := by
    intro x y h
    exact Subtype.ext (normOneSL_injective K L b (congrArg Subtype.val h))
  have hs : Function.Surjective k := by
    intro y
    obtain ⟨x,hx⟩ := center_le_normOne_range K L b y.property
    exact ⟨⟨x,(hmem x).mpr (hx.symm ▸ y.property)⟩,Subtype.ext hx⟩
  have hk : Nat.card v.ker = Nat.card (Subgroup.center (SL(2,K))) :=
    Nat.card_congr (Equiv.ofBijective k ⟨hi,hs⟩)
  have hn := Subgroup.card_eq_card_quotient_mul_card_subgroup v.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange v).toEquiv,
    hk,specialLinearTwo_center_card_gcd hK,
    normOne_card K L (FiniteField.natCard_extension K p 2)] at hn
  have hr : Nat.card v.range = (Nat.card K+1)/(2:ℕ).gcd (Nat.card K-1) := by
    rw [hn,Nat.mul_div_cancel _ (Nat.gcd_pos_of_pos_left _ (by decide : 0<2))]
  letI : IsCyclic v.range := isCyclic_of_surjective v.rangeRestrict v.rangeRestrict_surjective
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=v.range)
  exact ⟨x.val,(orderOf_injective v.range.subtype Subtype.val_injective x).trans (hx.trans hr)⟩

#print axioms exists_psl_order_nonsplit

end FiniteField

end HS.AlmostSimple.RankTwo
