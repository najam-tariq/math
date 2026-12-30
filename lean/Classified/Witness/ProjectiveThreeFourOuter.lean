module

public import Witness.ProjectiveThreeFourOuterFilter
public import Witness.ProjectiveThreeFourInvolutions
public import Witness.ProjectiveThreeFourSmallQuotient
public import Witness.ProjectiveFourThreeOuter

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.PSL34

private theorem scalar_check_iff (x : SL3) : proj x=1 ↔ scalarCheck (raw x) := by
  change proj x=1 ↔ scalarCheck x.val
  rw [← map_one proj]
  constructor
  · intro h
    obtain ⟨c,hc⟩ := raw_scalar_of_proj_eq h
    change x.val=c • (1:M) at hc
    have h0 := congrArg (fun m : M => m 0 0) hc
    have h1 : x.val 0 0=c := by
      change x.val 0 0=c*((1:M) 0 0) at h0
      simpa only [Matrix.one_apply_eq,mul_one] using h0
    unfold scalarCheck
    rw [h1]
    exact hc
  · intro h
    exact proj_eq_of_raw_scalar (x:=x) (y:=1) (c:=x.val 0 0) h

set_option maxRecDepth 18000 in
private theorem pair_rel_five : (AP*BP)^5=1 := by
  rw [←map_mul,←map_pow]
  exact (scalar_check_iff _).mpr (by decide +kernel)

set_option maxRecDepth 18000 in
private theorem pair_rel_three : (AP*BP*AP^6*BP)^3=1 := by
  rw [←map_pow proj A₇,←map_mul,←map_mul,←map_mul,←map_pow]
  exact (scalar_check_iff _).mpr (by decide +kernel)

private def repB (i : Fin 12) : SL3 := ⟨representativeRaw i,by
  revert i
  decide +kernel⟩

def first (i : Fin 12) : Projective3 := AP^baseExponent (representativeBase i)
def second (i : Fin 12) : Projective3 := proj (repB i)

/- The twelve checked pairs cover the images of the actual generating
pair under every automorphism, up to simultaneous inner conjugacy. -/
attribute [local irreducible] baseRaw baseInv rowRep rowPower rowRaw rowBase representativeRaw
  representativeBase baseExponent

set_option maxHeartbeats 1200000 in
theorem projective_three_four_pair_forms (f : MulAut Projective3) :
    ∃ (i : Fin 12) (g : Projective3),
      (MulAut.conj g*f) AP=first i ∧ (MulAut.conj g*f) BP=second i := by
  have hOrd : orderOf (f AP)=7 := (orderOf_injective f.toMonoidHom f.injective AP).trans proj_A₇_order
  obtain ⟨g,k,hg⟩ := psl_singer_normalized (f AP) hOrd
  let φ : MulAut Projective3 := MulAut.conj g⁻¹*f
  have hA : φ AP=AP^baseExponent k := by
    unfold φ
    rw [MulAut.mul_apply,hg,←MulAut.mul_apply,←map_mul,inv_mul_cancel,map_one]
    rfl
  have hi : (φ BP)^2=1 := by rw [←map_pow,BP_square_one,map_one]
  obtain ⟨u,v,hv,hB⟩ := involution_has_rank_one_lift hi
  let D : SL3 := FieldRankOne.element u v hv
  let C : SL3 := A₇^baseExponent k
  have hC : φ AP=proj C := by
    rw [hA]
    exact (map_pow proj A₇ _).symm
  have hDr : raw D=FieldRankOne.T u v := rfl
  have hCr : raw C=baseRaw k := by
    change raw (A₇^baseExponent k)=baseRaw k
    rw [map_pow]
    exact base_power_correct k
  have h5 : proj ((C*D)^5)=1 := by
    simpa only [map_pow,map_mul,map_one,hC,hB,D] using congrArg φ pair_rel_five
  have h3 : proj ((C*D*C^6*D)^3)=1 := by
    simpa only [map_pow,map_mul,map_one,hC,hB,D] using congrArg φ pair_rel_three
  have hfive := (scalar_check_iff ((C*D)^5)).mp h5
  rw [map_pow,map_mul,hCr,hDr] at hfive
  have hthree := (scalar_check_iff ((C*D*C^6*D)^3)).mp h3
  rw [map_pow,map_mul,map_mul,map_mul,map_pow raw C 6,hCr,hDr,base_inverse_correct] at hthree
  obtain ⟨r,hr,he⟩ := outer_table_filter k u v hv ⟨hfive,hthree⟩
  obtain ⟨hRep,hRel⟩ := row_relation r
  rw [hr] at hRep hRel
  let c := C^rowPower r
  have hrawc : raw c=(baseRaw k)^rowPower r := by rw [show c=C^rowPower r from rfl,map_pow,hCr]
  have hc : c*repB (rowRep r)=D*c := by
    apply raw_injective
    rw [map_mul,map_mul,hrawc,hDr,←he]
    exact hRel
  have hp : proj D=MulAut.conj (proj c) (second (rowRep r)) := by
    change proj D=MulAut.conj (proj c) (proj (repB (rowRep r)))
    rw [MulAut.conj_apply,←map_inv,←map_mul,←map_mul,hc,mul_assoc,mul_inv_cancel,mul_one]
  let z := proj c
  have hφ : MulAut.conj (z⁻¹*g⁻¹)*f=MulAut.conj z⁻¹*φ := by simp [φ,map_mul,mul_assoc]
  refine ⟨rowRep r,z⁻¹*g⁻¹,?_,?_⟩
  · rw [hφ,MulAut.mul_apply,hA,first,hRep]
    have hz : z=(AP^baseExponent k)^rowPower r := by
      change proj (C^rowPower r)=_
      rw [map_pow,←hC,hA]
    have hcomm : Commute z (AP^baseExponent k) :=
      hz.symm ▸ (Commute.refl (AP^baseExponent k)).pow_left (rowPower r)
    rw [MulAut.conj_apply,inv_inv,hcomm.inv_left.eq,mul_assoc,inv_mul_cancel,mul_one]
  · rw [hφ,MulAut.mul_apply,hB,show FieldRankOne.element u v hv=D from rfl,hp]
    change (MulAut.conj z⁻¹) ((MulAut.conj z) (second (rowRep r))) = second (rowRep r)
    rw [←MulAut.mul_apply,←map_mul,inv_mul_cancel,map_one]
    rfl

theorem psl_three_four_outer_le_twelve : Nat.card (OuterAut Projective3)≤12 := by
  classical
  let q := QuotientGroup.mk' (innerAut Projective3)
  choose rep hrep using QuotientGroup.mk'_surjective (innerAut Projective3)
  choose j s hA hB using projective_three_four_pair_forms
  have ht (g : Projective3) : q (MulAut.conj g)=1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨g,rfl⟩
  let k (x : OuterAut Projective3) : Fin 12 := j (rep x)
  have hi : Function.Injective k := by
    intro x y hxy
    have ha := (hA (rep x)).trans ((congrArg first hxy).trans (hA (rep y)).symm)
    have hb := (hB (rep x)).trans ((congrArg second hxy).trans (hB (rep y)).symm)
    have he := congrArg q (MulEquiv.toMonoidHom_injective (projective_pair_hom_ext _ _ ha hb))
    rw [map_mul,map_mul,ht,ht,one_mul,one_mul] at he
    exact (hrep x).symm.trans (he.trans (hrep y))
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective k hi

theorem pslThreeFour_almostSimple_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(3,FourField))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) : CosetIndexRepetition G := by
  let E := e.trans actualEquiv.symm
  apply extension_of_small_quotient N E
  have hOut := Nat.card_congr (outerAutCongr E).toEquiv
  have hle : Nat.card (OuterAut N)≤12 := hOut.symm ▸ psl_three_four_outer_le_twelve
  letI : Finite (MulAut N) := Finite.of_injective (fun f => (f : N→N)) DFunLike.coe_injective
  letI : Finite (OuterAut N) := inferInstanceAs (Finite ((MulAut N) ⧸ innerAut N))
  exact (Nat.le_of_dvd Nat.card_pos (quotient_card_dvd_outer N hC)).trans hle

#print axioms projective_three_four_pair_forms
#print axioms psl_three_four_outer_le_twelve
#print axioms pslThreeFour_almostSimple_extension
end HS.AlmostSimple.PSL34
