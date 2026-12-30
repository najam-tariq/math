import Witness.LanfordUniformTimeJet
import Witness.LanfordRealReturn
import Witness.PositiveVelocityFlow

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- A normalized return of a jointly smooth time curve has a global
smooth representative near any time with a nonzero endpoint scale.
The extension is even in space and preserves its tip everywhere. -/
theorem exists_smooth_real_return_germ {G : ℝ×ℝ→ℝ}
    (hG : ContDiff ℝ shapeSmoothOrder G)
    (he : ∀ t, Function.Even (fun x => G (t,x))) (h0 : ∀ t, G (t,0)=1)
    (t : ℝ) (hs : G (t,1)≠0) :
    ∃ H : ℝ×ℝ→ℝ, ContDiff ℝ shapeSmoothOrder H ∧
      (∀ τ, Function.Even (fun x => H (τ,x))) ∧ (∀ τ, H (τ,0)=1) ∧
      ∀ᶠ τ in 𝓝 t, ∀ x : ℝ, H (τ,x)=normalizedRealReturn (fun y => G (τ,y)) x := by
  let s := fun τ : ℝ => G (τ,1)
  have hS : ContDiff ℝ shapeSmoothOrder s := hG.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨a,ha,_,δ,hδ,hEq,_⟩ := positive_reciprocal_speed_extension (le_refl t) (hS.pow 2)
    (fun y (hy : y∈Icc t t) => sq_pos_of_ne_zero
      (show s y≠0 from (le_antisymm hy.2 hy.1).symm ▸ hs))
  let U := fun z : ℝ×ℝ => s z.1*z.2
  let V := fun z : ℝ×ℝ => G (z.1,U z)
  let W := fun z : ℝ×ℝ => G (z.1,V z)
  let W₀ := fun z : ℝ×ℝ => W (z.1,0)
  let b := fun τ : ℝ => s τ*a τ
  let H := fun z : ℝ×ℝ => (W z-W₀ z)*b z.1+1
  have hU : ContDiff ℝ shapeSmoothOrder U := (hS.comp contDiff_fst).mul contDiff_snd
  have hV : ContDiff ℝ shapeSmoothOrder V := hG.comp (contDiff_fst.prodMk hU)
  have hW : ContDiff ℝ shapeSmoothOrder W := hG.comp (contDiff_fst.prodMk hV)
  have hW₀ : ContDiff ℝ shapeSmoothOrder W₀ := hW.comp (contDiff_fst.prodMk contDiff_const)
  have hb : ContDiff ℝ shapeSmoothOrder b := hS.mul ha
  refine ⟨H,((hW.sub hW₀).mul (hb.comp contDiff_fst)).add contDiff_const,?_,?_,?_⟩
  · intro τ x
    simp only [H,W,W₀,V,U,mul_neg,he τ (s τ*x)]
  · intro τ
    simp [H,W₀]
  filter_upwards [Ioo_mem_nhds (show t-δ<t by linarith) (show t<t+δ by linarith),
    hS.continuous.continuousAt.eventually_ne hs] with τ hτ hsn x
  have hEq' := hEq (Ioo_subset_Icc_self hτ)
  change a τ=((s τ)^2)⁻¹ at hEq'
  have hbn : b τ=(s τ)⁻¹ := by
    dsimp only [b]
    rw [hEq']
    field_simp
  have hWz : W₀ (τ,x)=s τ := by simp only [W₀,W,V,U,mul_zero,h0,s]
  change (W (τ,x)-W₀ (τ,x))*b τ+1=W (τ,x)/s τ
  rw [hWz,hbn,sub_mul,mul_inv_cancel₀ hsn,sub_add_cancel,div_eq_mul_inv]

#print axioms exists_smooth_real_return_germ

end
end FeigenbaumTangency
