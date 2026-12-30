import NT.DynamicalSystems.SpatialUniversality.SpatialBands
import NT.DynamicalSystems.SpatialUniversality.LinearExtension

namespace FeigenbaumSpatial
open Set Filter Function
open scoped Topology
noncomputable section

def shrink (a x : ℝ) := -a*x
def outerBranch (a : ℝ) (F : ℝ→ℝ) (x : ℝ) :=
  invFunOn F (Icc 0 1) (shrink a x)

variable {a : ℝ} {F : ℝ→ℝ}

theorem LinearModel.central (h : LinearModel a F) :
    shrink a '' core a=Icc (-a) (a^2) := by
  have hp := h.a_pos
  have hl : -a≤1 := by linarith
  have he : shrink a (-a)=a^2 := by unfold shrink; ring
  have he' : shrink a 1= -a := by simp [shrink]
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have hm : Antitone (shrink a) :=
      fun _ _ hx => mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hp.le)
    exact ⟨he'.symm.le.trans (hm hx.2),(hm hx.1).trans_eq he⟩
  · have hh := intermediate_value_Icc' hl (show Continuous (shrink a) by unfold shrink; fun_prop).continuousOn
    rwa [he,he'] at hh

theorem LinearModel.bands (h : LinearModel a F) :
    DyadicBranchData F (shrink a) (outerBranch a F) (core a) := by
  have hp := h.a_pos
  have hu := h.a_upper
  have hS : MapsTo (shrink a) (core a) (core a) := scale_mapsTo_core hp hu
  have hi : Icc (0:ℝ) 1⊆core a := Icc_subset_Icc_left (neg_nonpos.mpr hp.le)
  have hs : SurjOn F (Icc (0:ℝ) 1) (core a) := by
    have he := intermediate_value_Icc' zero_le_one h.continuous_right
    rw [h.identities.2.1,h.identities.1] at he
    exact he
  have hSi : Injective (shrink a) := fun _ _ he => mul_left_cancel₀ (neg_ne_zero.mpr hp.ne') he
  have hv (x : ℝ) (hx : x∈core a) : outerBranch a F x∈Icc (0:ℝ) 1 :=
    hs.mapsTo_invFunOn (hS hx)
  have he (x : ℝ) (hx : x∈core a) : F (outerBranch a F x)=shrink a x :=
    hs.rightInvOn_invFunOn (hS hx)
  have hv' (x : ℝ) (hx : x∈core a) : 1-a≤outerBranch a F x := by
    have hgap := (h.cubic (show 1-a∈Icc a (1-a) from ⟨by linarith,le_rfl⟩)).trans
      (bridge_ends h.scale).2.1
    have hsh : shrink a x∈Icc (-a) (a^2) := h.central ▸ mem_image_of_mem _ hx
    by_contra! hlt
    have hh := h.falling (show outerBranch a F x∈Ici 0 from (hv x hx).1)
      (show 1-a∈Ici (0:ℝ) from by change 0≤1-a; linarith) hlt
    rw [hgap,he x hx] at hh
    exact hh.not_ge hsh.2
  have hr (x : ℝ) (hx : x∈core a) : F (F (shrink a x))=shrink a (F x) :=
    first_return_identity hp hu h.tip h.tile hx
  refine ⟨Subset.antisymm h.invariant.image_subset (hs.mono hi Subset.rfl),hS,
    fun x hx => hi (hv x hx),hr,?_,hSi.injOn,?_,?_⟩
  · intro x hx
    have hx' : shrink a x∈Icc (-a) (a^2) := h.central ▸ mem_image_of_mem _ hx
    have ha2 : a^2≤a := by nlinarith only [hp,hu,mul_le_mul_of_nonneg_left hu hp.le]
    have ht : |shrink a x|≤a := abs_le.mpr ⟨hx'.1,hx'.2.trans ha2⟩
    have hlow : 0≤F (shrink a x) := by
      rw [h.tip _ (abs_le.mp ht),sub_nonneg,div_le_iff₀ hp]
      have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
      rw [sq_abs] at hh
      linarith
    exact h.decreasing.injOn ⟨hlow,(h.invariant (hS hx)).2⟩
      (hv _ (h.invariant hx)) ((hr x hx).trans (he _ (h.invariant hx)).symm)
  · intro x hx y hy hxy
    exact hSi ((he x hx).symm.trans ((congrArg F hxy).trans (he y hy)))
  · rw [h.central,disjoint_left]
    rintro _ hx ⟨y,hy,rfl⟩
    nlinarith only [hp,hu,mul_le_mul_of_nonneg_left hu hp.le,hx.2,hv' y hy]

#print axioms LinearModel.central
#print axioms LinearModel.bands

end
end FeigenbaumSpatial
