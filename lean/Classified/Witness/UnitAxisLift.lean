module

public import Witness.UnitAxis

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

theorem axis_shift [Finite K] (h : FieldSize K q) (hv : lengthSq v=0) (hu : pair v u=1)
    {g : SU K n} (hc : central v g) :
    ∃ c a : K, norm c=1 ∧ g.val *ᵥ u=c • (u+a • v) ∧
      ∀ w, pair v w=0 → g.val *ᵥ w=c • w := by
  let c := pair v (g.val *ᵥ u)
  have hn := preserve g v u
  rw [axis h hv hu hc,left_smul,hu] at hn
  change norm c=1 at hn
  have hc0 : c≠0 := fun e => one_ne_zero (hn.symm.trans ((norm_zero _).mpr e))
  have he : ∀ z, pair v z=0 → pair (g.val *ᵥ u-c • u) z=0 := by
    intro z hz
    have hh := preserve g u z
    rw [on_perp h hv hu hc hz,right_smul] at hh
    rw [left_sub,left_smul,sub_eq_zero]
    apply mul_left_cancel₀ hc0
    rw [←mul_assoc,mul_comm c (star c),show star c*c=1 from hn,one_mul]
    exact hh
  let d := pair u (g.val *ᵥ u-c • u)
  refine ⟨c,d/c,hn,?_,fun _ => on_perp h hv hu hc⟩
  rw [smul_add,smul_smul,mul_div_cancel₀ _ hc0,add_comm]
  exact sub_eq_iff_eq_add.mp (perp_scalar hu he)

theorem axis_trace (hv : lengthSq v=0) (hu : pair v u=1) {g : SU K n}
    {c a : K} (hn : norm c=1) (he : g.val *ᵥ u=c • (u+a • v)) : star a= -a := by
  have hv' : pair v v=0 := hv
  have hu' : pair u v=1 := by rw [←flip,hu,star_one]
  have hh := preserve g u u
  rw [he,left_smul,right_smul,←mul_assoc,show star c*c=1 from hn,one_mul] at hh
  simp only [left_add,right_add,left_smul,right_smul,hu,hv',hu',mul_zero,add_zero,mul_one] at hh
  linear_combination hh

theorem central_shape [Finite K] (h : FieldSize K q) (hv : lengthSq v=0) (hu : pair v u=1)
    {g : SU K n} (hc : central v g) :
    ∃ c : K, ∃ t : traceZero K, g.val=c • (transvection hv t).val := by
  obtain ⟨c,a,hn,he,hw⟩ := axis_shift h hv hu hc
  let t : traceZero K := ⟨a,axis_trace hv hu hn he⟩
  refine ⟨c,t,mulVec_injective (funext fun x => ?_)⟩
  have hh := hw (x-pair v x • u) (by simp [hu])
  rw [mulVec_sub,mulVec_smul,he,smul_sub,smul_comm (pair v x) c,smul_add,
    smul_add] at hh
  rw [smul_mulVec,tr_apply]
  change g.val *ᵥ x=c • (x+(a*pair v x) • v)
  rw [mul_comm a,SemigroupAction.mul_smul,smul_add]
  rw [sub_eq_iff_eq_add.mp hh]
  abel

#print axioms axis_shift
#print axioms axis_trace

end
end HS.AlmostSimple.Hermitian
