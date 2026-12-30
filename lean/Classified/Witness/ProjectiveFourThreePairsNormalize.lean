module

public import Witness.ProjectiveFourThreeSingerNormalization
public import Witness.ProjectiveBinaryFiveOuter

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.TernaryRankOne.PSL43Pair

private theorem scalar_raw_iff (x : Four) : project 4 x=1 ↔ scalarCheck (raw4 x) := by
  change (↑x : Four ⧸ Subgroup.center Four)=1 ↔ scalarCheck (raw4 x)
  rw [QuotientGroup.eq_one_iff,Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨c,hc,he⟩
    rw [Fintype.card_fin] at hc
    rcases (by decide +kernel : ∀ t : K, t^4=1 → t=1 ∨ t=2) c hc with rfl | rfl
    · left
      change x.val=1
      rw [←he]
      exact map_one (Matrix.scalar (Fin 4))
    · exact Or.inr he.symm
  · rintro (h | h)
    · refine ⟨1,one_pow _,?_⟩
      change x.val=1 at h
      exact (map_one (Matrix.scalar (Fin 4))).trans h.symm
    · exact ⟨2,by decide +kernel,h.symm⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem pair_rel_four : ((AP^2)*BP)^4=1 := by
  rw [←map_pow,←map_mul,←map_pow]
  apply (scalar_raw_iff _).mpr
  rw [map_pow,map_mul,map_pow]
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem pair_rel_twenty : (AP*BP)^20=1 := by
  rw [←map_mul,←map_pow]
  apply (scalar_raw_iff _).mpr
  rw [map_pow,map_mul]
  decide +kernel

private theorem rep_det (i : Fin 4) : (representativeRaw i).det=1 := by
  fin_cases i <;> decide +kernel

private def repB (i : Fin 4) : Four := ⟨representativeRaw i,rep_det i⟩

def first (i : Fin 4) : PSL(4,K) := AP^baseExponent (representativeRow i)
def second (i : Fin 4) : PSL(4,K) := project 4 (repB i)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem row_relation (r : CandidateRow) :
    representativeRow (rowRep r)=rowBase r ∧
    (baseRaw (rowBase r))^rowPower r * representativeRaw (rowRep r) =
      rowRaw r * (baseRaw (rowBase r))^rowPower r := by
  revert r
  decide +kernel

/-- Every automorphism has one of four normalized orders of generator
images, up to simultaneous inner conjugation. -/
theorem psl_four_three_pair_forms (f : MulAut (PSL(4,K))) :
    ∃ (i : Fin 4) (g : PSL(4,K)),
      (MulAut.conj g*f) AP=first i ∧ (MulAut.conj g*f) BP=second i := by
  have hOrd : orderOf (f AP)=13 := (orderOf_injective f.toMonoidHom f.injective AP).trans order_aP
  obtain ⟨g,k,hg⟩ := psl_singer_normalized (f AP) hOrd
  let φ : MulAut (PSL(4,K)) := MulAut.conj g⁻¹*f
  have hA : φ AP=AP^baseExponent k := by
    change (MulAut.conj g⁻¹) (f AP)=_
    rw [hg,←MulAut.mul_apply,←map_mul,inv_mul_cancel,map_one]
    rfl
  obtain ⟨u,v,hv,hB⟩ := automorphism_B_rankOne φ
  let D : Four := element u v hv
  let C : Four := A^baseExponent k
  have hC : φ AP=project 4 C := by
    rw [hA]
    exact (map_pow (project 4) A _).symm
  have hDr : raw4 D=T u v := rfl
  have hCr : raw4 C=baseRaw k := by
    change raw4 (A^baseExponent k)=baseRaw k
    rw [map_pow]
    exact base_power_correct k
  have h₄ : project 4 ((C^2*D)^4)=1 := by
    simpa only [map_pow,map_mul,map_one,hC,hB,D] using congrArg φ pair_rel_four
  have h₂₀ : project 4 ((C*D)^20)=1 := by
    simpa only [map_pow,map_mul,map_one,hC,hB,D] using congrArg φ pair_rel_twenty
  have hsmall := (scalar_raw_iff _).mp h₄
  rw [map_pow,map_mul,map_pow,hCr,hDr,pow_two,base_squared_correct] at hsmall
  have hlarge := (scalar_raw_iff _).mp h₂₀
  rw [map_pow,map_mul,hCr,hDr] at hlarge
  obtain ⟨r,hr,he⟩ := outer_table_filter k u v hv hsmall hlarge
  obtain ⟨hRep,hRel⟩ := row_relation r
  rw [hr] at hRep hRel
  let c := C^rowPower r
  have hrawc : raw4 c=(baseRaw k)^rowPower r := by rw [show c=C^rowPower r from rfl,map_pow,hCr]
  have hc : c*repB (rowRep r)=D*c := by
    apply raw4_injective
    rw [map_mul,map_mul,hrawc,hDr,←he]
    exact hRel
  have hp : project 4 D=MulAut.conj (project 4 c) (second (rowRep r)) := by
    change project 4 D=MulAut.conj (project 4 c) (project 4 (repB (rowRep r)))
    rw [MulAut.conj_apply,←map_inv,←map_mul,←map_mul,hc,mul_assoc,mul_inv_cancel,mul_one]
  let z := project 4 c
  have hφ : MulAut.conj (z⁻¹*g⁻¹)*f=MulAut.conj z⁻¹*φ := by simp [φ,map_mul,mul_assoc]
  refine ⟨rowRep r,z⁻¹*g⁻¹,?_,?_⟩
  · rw [hφ,MulAut.mul_apply,hA,first,hRep]
    have hz : z=(AP^baseExponent k)^rowPower r := by
      change project 4 (C^rowPower r)=_
      rw [map_pow,←hC,hA]
    have hcomm : Commute z (AP^baseExponent k) :=
      hz.symm ▸ (Commute.refl (AP^baseExponent k)).pow_left (rowPower r)
    rw [MulAut.conj_apply,inv_inv,hcomm.inv_left.eq,mul_assoc,inv_mul_cancel,mul_one]
  · rw [hφ,MulAut.mul_apply,hB,show element u v hv=D from rfl,hp]
    change (MulAut.conj z⁻¹) ((MulAut.conj z) (second (rowRep r))) = second (rowRep r)
    rw [←MulAut.mul_apply,←map_mul,inv_mul_cancel,map_one]
    rfl

#print axioms psl_four_three_pair_forms
end HS.AlmostSimple.TernaryRankOne.PSL43Pair
