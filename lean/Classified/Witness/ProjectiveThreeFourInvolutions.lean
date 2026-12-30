module

public import Witness.ProjectiveThreeFourCyclicRows

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.PSL34

private theorem lifts_to_square_one {g : Projective3} (hg : g^2=1) :
    ∃ a : SL3, proj a=g ∧ a^2=1 := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL3) g
  change (proj x)^2=1 at hg
  have hcenter : x^2∈Subgroup.center SL3 :=
    (QuotientGroup.eq_one_iff _).mp ((map_pow proj x 2).trans hg)
  let z : Subgroup.center SL3 := ⟨x^2,hcenter⟩
  have hz : z^3=1 := by
    have h := pow_card_eq_one' (x:=z)
    rwa [center_card] at h
  have hz' : (x^2)^3=1 := congrArg Subtype.val hz
  refine ⟨x^3,?_,?_⟩
  · rw [map_pow,pow_succ,hg,one_mul]
    rfl
  · change (x^3)^2=1
    rwa [pow_right_comm]

private theorem mul_self_of_shift {a : M} (h : a*a=1) :
    (a+1)*(a+1)=0 := by
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,h,Matrix.mul_one,Matrix.one_mul,Matrix.one_mul]
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply,Matrix.zero_apply]
  rw [show ((1:M) i j+a i j)+(a i j+(1:M) i j) =
    ((1:M) i j+(1:M) i j)+(a i j+a i j) by ac_rfl, char_two_add_self,char_two_add_self,zero_add]

set_option maxHeartbeats 1200000 in
private theorem square_zero_is_rank_one (N : M) (hN : N*N=0) :
    ∃ u v : V, N=vecMulVec u v ∧ v ⬝ᵥ u=0 := by
  by_cases hn : N=0
  · exact ⟨0,0,by simp [hn],by simp⟩
  let L := Matrix.toLin' N
  have hle : LinearMap.range L ≤ LinearMap.ker L := by
    rintro x ⟨y,rfl⟩
    rw [LinearMap.mem_ker]
    change N *ᵥ (N *ᵥ y)=0
    rw [Matrix.mulVec_mulVec,hN,Matrix.zero_mulVec]
  have hrk : Module.finrank K (LinearMap.range L)≤1 := by
    have hl := Submodule.finrank_mono hle
    have he := LinearMap.finrank_range_add_finrank_ker L
    have h3 : Module.finrank K V=3 := by simp [V]
    change Module.finrank K (LinearMap.range L) + Module.finrank K (LinearMap.ker L) =
      Module.finrank K V at he
    rw [h3] at he
    omega
  have hnon : ∃ y : V, L y≠0 := by
    by_contra! hh
    apply hn
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    simpa [L] using hh x
  obtain ⟨y,hy⟩ := hnon
  let u := L y
  have hu : u≠0 := hy
  have hspan : Submodule.span K ({u}:Set V)=LinearMap.range L := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      simp only [Set.singleton_subset_iff]
      exact ⟨y,rfl⟩
    · rwa [finrank_span_singleton hu]
  have hcols (j : Fin 3) : ∃ c : K, c • u = N.col j := by
    have hc : N.col j ∈ Submodule.span K ({u}:Set V) := by
      rw [hspan]
      refine ⟨Pi.single j 1,?_⟩
      change N *ᵥ Pi.single j 1=N.col j
      exact Matrix.mulVec_single_one _ _
    exact Submodule.mem_span_singleton.mp hc
  choose v hv using hcols
  have he : N=vecMulVec u v := by
    apply Matrix.ext
    intro i j
    have h := congrFun (hv j) i
    change v j*u i=N i j at h
    rw [Matrix.vecMulVec_apply,mul_comm,h]
  refine ⟨u,v,he,?_⟩
  rw [he,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul] at hN
  exact (smul_eq_zero.mp hN).resolve_right (he ▸ hn)

/-- In characteristic two any projective involution has a matrix
representative differing from the identity by a rank-one operator. -/
theorem involution_has_rank_one_lift {g : Projective3} (hg : g^2=1) :
    ∃ u v : V, ∃ h : v ⬝ᵥ u=0, g=proj (FieldRankOne.element u v h) := by
  obtain ⟨a,ha,h2⟩ := lifts_to_square_one hg
  have hm : a.val*a.val=1 := congrArg raw (show a*a=1 by simpa only [pow_two] using h2)
  obtain ⟨u,v,he,hv⟩ := square_zero_is_rank_one (a.val+1) (mul_self_of_shift hm)
  refine ⟨u,v,hv,ha.symm.trans (congrArg proj ?_)⟩
  apply Subtype.ext
  change a.val=1+vecMulVec u v
  rw [←he,←add_assoc,add_comm (1:M) a.val,add_assoc]
  have h1 : (1:M)+1=0 := by
    apply Matrix.ext
    intro i j
    exact char_two_add_self _
  rw [h1,add_zero]

#print axioms involution_has_rank_one_lift
end HS.AlmostSimple.PSL34
