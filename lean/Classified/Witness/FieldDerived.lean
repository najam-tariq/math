module

public import Witness.FieldSemiGroup
public import Witness.ProjectiveRankTwoOuter

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

theorem ring_comm [Finite K] (σ τ : K ≃+* K) : τ.trans σ=σ.trans τ := by
  letI := Fintype.ofFinite K
  obtain ⟨p,hc,_,hp,_⟩ := FiniteField.card' K
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP K p := hc
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  let lift (u : K ≃+* K) : K ≃ₐ[ZMod p] K := { u with
    commutes' := by
      intro x
      obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
      rw [map_intCast (algebraMap (ZMod p) K)]
      exact map_intCast u k }
  letI := IsCyclic.commGroup (α:=K ≃ₐ[ZMod p] K)
  exact congrArg AlgEquiv.toRingEquiv (mul_comm (lift σ) (lift τ))

theorem derived_basis [Finite K] (hn : 3≤n) :
    Subgroup.derivedSeries (MulAut (PSL(n,K))) 2 ≤ (basisAut K n).range := by
  rw [Subgroup.derivedSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  obtain ⟨g,σ,rfl⟩ := derived_semi hn hx
  obtain ⟨h,τ,rfl⟩ := derived_semi hn hy
  let A := g * GeneralLinearGroup.map σ.toRingHom h
  let B := h * GeneralLinearGroup.map τ.toRingHom g
  refine ⟨A*B⁻¹,?_⟩
  conv_rhs => rw [commutatorElement_def,mul_assoc,←_root_.mul_inv_rev]
  have hm (a b : Change K n) (r s : K ≃+* K) :
      basisAut K n a * fieldAut n r * (basisAut K n b * fieldAut n s) =
      basisAut K n (a * GeneralLinearGroup.map r.toRingHom b) * fieldAut n (s.trans r) := by
    rw [map_mul,←field_comp,mul_assoc,←mul_assoc (fieldAut n r),field_basis]
    simp only [mul_assoc]
  conv_rhs => rw [hm,hm,ring_comm σ τ,_root_.mul_inv_rev,←mul_assoc,mul_inv_cancel_right]
  rw [map_mul,map_inv]

theorem derived_inner [Finite K] (hn : 3≤n) :
    Subgroup.derivedSeries (MulAut (PSL(n,K))) 3 ≤ innerAut (PSL(n,K)) := by
  rw [Subgroup.derivedSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  obtain ⟨g,rfl⟩ := derived_basis hn hx
  obtain ⟨h,rfl⟩ := derived_basis hn hy
  have hd : GeneralLinearGroup.det ⁅g,h⁆=1 := by
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
  let z : SL(n,K) := ⟨⁅g,h⁆.val,by rw [←GeneralLinearGroup.val_det_apply,hd]; rfl⟩
  refine ⟨project n z,?_⟩
  rw [←map_commutatorElement,←basis_inner]
  exact congrArg (basisAut K n) (Units.ext rfl)

theorem outer_solvable [Finite K] (hn : 3≤n) : Group.IsSolvable (OuterAut (PSL(n,K))) := by
  refine ⟨3,?_⟩
  have hs := map_derivedSeries_eq (QuotientGroup.mk'_surjective (innerAut (PSL(n,K)))) 3
  refine hs.symm.trans ?_
  apply bot_unique
  rintro _ ⟨f,hf,rfl⟩
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff f).mpr (derived_inner hn hf))

#print axioms derived_inner
#print axioms outer_solvable

end HS.AlmostSimple.FieldGeometry
