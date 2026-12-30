module

public import Witness.UnitShear

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

theorem tr_apply (hv : lengthSq v=0) (a : traceZero K) (x : Vec K n) :
    (transvection hv a).val *ᵥ x=x+(a.val*pair v x) • v := by
  change (1+a.val • vecMulVec v (star v)) *ᵥ x=_
  rw [add_mulVec,one_mulVec,smul_mulVec,outer_vec,smul_smul]

theorem tr_flag (hv : lengthSq v=0) (a : traceZero K) : transvection hv a∈flag v :=
  ⟨tr_fix hv a,fun x _ => ⟨_,tr_apply hv a x⟩⟩

def central (v : Vec K n) (g : SU K n) := ∀ k∈flag v, Commute g k

theorem axis [Finite K] (h : FieldSize K q) (hv : lengthSq v=0) (hu : pair v u=1)
    {g : SU K n} (hc : central v g) : g.val *ᵥ v=pair v (g.val *ᵥ u) • v := by
  obtain ⟨t,ht,ht'⟩ := skew_exists h
  let a : traceZero K := ⟨t,ht'⟩
  have he := congrArg (fun k : SU K n => k.val *ᵥ u) (hc _ (tr_flag hv a)).eq
  try dsimp only at he
  rw [act_mul,act_mul,tr_apply,tr_apply,hu,mul_one,mulVec_add,mulVec_smul,
    add_right_inj,SemigroupAction.mul_smul] at he
  exact (smul_right_injective _ ht) he

theorem shift [Finite K] (h : FieldSize K q) (hv : lengthSq v=0) (hu : pair v u=1)
    {g : SU K n} (hc : central v g) (hw : pair v w=0) :
    g.val *ᵥ w=pair v (g.val *ᵥ u) • w+
      (pair v (g.val *ᵥ u)*pair w u-pair w (g.val *ᵥ u)) • v := by
  obtain ⟨k,hk,t,ht⟩ := shear_exists h (show pair v v=0 from hv) hw
  have he := congrArg (fun j : SU K n => j.val *ᵥ u) (hc k hk).eq
  try dsimp only at he
  rw [act_mul,act_mul,ht,ht,hu,one_smul,mul_one,mulVec_add,mulVec_add,mulVec_smul,
    axis h hv hu hc,smul_smul,add_assoc,add_assoc,add_right_inj] at he
  rw [eq_sub_of_add_eq he,add_sub_assoc,←sub_smul]
  ring_nf

theorem on_perp [Finite K] (h : FieldSize K q) (hv : lengthSq v=0) (hu : pair v u=1)
    {g : SU K n} (hc : central v g) (hw : pair v w=0) :
    g.val *ᵥ w=pair v (g.val *ᵥ u) • w := by
  obtain ⟨b,hb⟩ := nonfixed h
  let c := pair v (g.val *ᵥ u)
  let a := c*pair w u-pair w (g.val *ᵥ u)
  have he := shift h hv hu hc (w:=b • w) (by simp [hw])
  rw [mulVec_smul,shift h hv hu hc hw,smul_add,smul_smul,smul_smul,smul_smul,
    mul_comm b c,left_smul,left_smul,add_right_inj] at he
  have hh : b • (a • v)=star b • (a • v) := by
    rw [smul_smul,smul_smul]
    exact he.trans (by unfold a c; ring_nf)
  have hz : a • v=0 := by
    by_contra e
    exact hb ((smul_left_injective K e) hh.symm)
  exact (shift h hv hu hc hw).trans (by rw [show c*pair w u-pair w (g.val *ᵥ u)=a from rfl,hz,add_zero])

#print axioms on_perp

end
end HS.AlmostSimple.Hermitian
