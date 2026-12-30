module

public import Witness.FieldUpper

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

def descend (f : MulAut (SL(n,K))) : MulAut (PSL(n,K)) :=
  QuotientGroup.congr _ _ f (Subgroup.characteristic_iff_map_eq.mp inferInstance f)

theorem descend_apply (f : MulAut (SL(n,K))) (x : SL(n,K)) :
    descend f (project n x) = project n (f x) := rfl

theorem gen_edge (i j : Fin n) (h : i≠j) {a : K} (ha : a≠0) :
    Edge (gen i j h a) (Pi.single i 1) (Pi.single j a) := by
  refine ⟨?_,?_,by rw [dotProduct_single_one]; simp [h],rfl⟩
  · intro he
    simpa using congrFun he i
  · intro he
    exact ha (by simpa using congrFun he j)

theorem root_conj {x : PSL(n,K)} (h : Root x) (g : PSL(n,K)) :
    Root (g*x*g⁻¹) := by
  obtain ⟨u,v,h⟩ := h
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(n,K))) g
  refine ⟨g.val *ᵥ u,v ᵥ* (g⁻¹).val,?_,?_,?_,?_⟩
  · intro he
    have hh := congrArg (fun w => (g⁻¹).val *ᵥ w) he
    try dsimp only at hh
    rw [Matrix.mulVec_mulVec,raw_inv_mul,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
    exact h.left hh
  · intro he
    have hh := congrArg (fun w => w ᵥ* g.val) he
    try dsimp only at hh
    rw [Matrix.vecMul_vecMul,raw_inv_mul,Matrix.vecMul_one,Matrix.zero_vecMul] at hh
    exact h.right hh
  · rw [Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,raw_inv_mul,Matrix.vecMul_one,h.orth]
  · have he := element_conj g u v h.orth
    conv_rhs => rw [←h.value]
    change _ = project n g * project n (element u v h.orth) * (project n g)⁻¹
    rw [←map_inv,←map_mul,←map_mul]
    apply congrArg (project n)
    exact Subtype.ext he.symm

variable [Finite K]

private theorem central_root (hn : 3≤n) (x : PSL(n,K)) (hx : x≠1)
    (hc : ∀ u∈upper K n, Commute (project n u) x) :
    ∃ a : K, a≠0 ∧ x=gen (lo hn) (hi hn) (ends hn).ne a := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(n,K))) x
  obtain ⟨a,ha⟩ := central_corner hn g hc
  exact ⟨a,fun e => hx (ha.trans (by rw [e,zero_gen])),ha⟩

/-- The center of a Sylow subgroup containing the triangular group
has a nonidentity member. Its entire automorphism orbit consists of roots. -/
theorem corner_orbit (hn : 3≤n) :
    ∃ a : K, a≠0 ∧ ∀ f : MulAut (PSL(n,K)), Root (f (gen (lo hn) (hi hn) (ends hn).ne a)) := by
  letI := Fintype.ofFinite K
  obtain ⟨p,_,d,hp,hq⟩ := FiniteField.card' K
  letI : Fact p.Prime := ⟨hp⟩
  rw [← Nat.card_eq_fintype_card] at hq
  obtain ⟨P,hP⟩ := (upper_pgroup hq n).exists_le_sylow
  let x := gen (lo hn) (hi hn) (ends hn).ne (1:K)
  have hx : x∈P := hP ⟨_,in_upper _ _ (ends hn),rfl⟩
  letI : Nontrivial P := ⟨⟨⟨x,hx⟩,1,fun h =>
    gen_ne _ _ (ends hn).ne (one_ne_zero (α:=K)) (congrArg Subtype.val h)⟩⟩
  letI := P.isPGroup'.center_nontrivial
  obtain ⟨z,hz⟩ := exists_ne (1:Subgroup.center P)
  have hne : z.val.val≠1 := fun h => hz (Subtype.ext (Subtype.ext h))
  have hc (y : PSL(n,K)) (hy : y∈P) : Commute y z.val.val :=
    congrArg (fun w : P => w.val) ((Subgroup.mem_center_iff.mp z.property) ⟨y,hy⟩)
  obtain ⟨a,ha,he⟩ := central_root hn _ hne (fun u hu => hc _ (hP ⟨u,hu,rfl⟩))
  refine ⟨a,ha,fun f => ?_⟩
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (PSL(n,K)) P (f • P)
  let k := MulAut.conj g⁻¹ * f
  have hk : k • P=P := by
    dsimp only [k]
    rw [SemigroupAction.mul_smul,←hg,Sylow.smul_def,←SemigroupAction.mul_smul,
      ←map_mul,inv_mul_cancel,map_one,one_smul]
  have hm : P.toSubgroup.map k.toMonoidHom=P.toSubgroup := by
    have hh := congrArg (fun S : Sylow p (PSL(n,K)) => S.toSubgroup) hk
    change (k • P : Sylow p (PSL(n,K))).toSubgroup=P.toSubgroup at hh
    rw [Sylow.pointwise_smul_def,Subgroup.pointwise_smul_def] at hh
    exact hh
  have hc' (u : SL(n,K)) (hu : u∈upper K n) : Commute (project n u) (k z.val.val) := by
    have hi : project n u∈P.toSubgroup.map k.toMonoidHom := hm.symm ▸ hP ⟨u,hu,rfl⟩
    obtain ⟨y,hy,hyu⟩ := hi
    change k y=project n u at hyu
    rw [←hyu]
    exact (hc y hy).map k
  obtain ⟨b,hb,hb'⟩ := central_root hn _ (fun h => hne (k.injective (h.trans (map_one k).symm))) hc'
  have ht : Root (k z.val.val) := by rw [hb']; exact ⟨_,_,gen_edge _ _ _ hb⟩
  have H := root_conj ht g
  rw [←he]
  simpa [k,MulAut.mul_apply,MulAut.conj_apply,mul_assoc] using H

#print axioms corner_orbit

end HS.AlmostSimple.FieldGeometry
