import Witness.LanfordActualHyperbolicity
import Witness.LanfordStrictReturn
import Witness.LanfordStableCoordinates
import Witness.LanfordStableGraph

namespace FeigenbaumTangency
open Set Filter Function
open scoped NNReal Topology
noncomputable section

abbrev LanfordStablePoint := ℝ×WienerCoeffs
abbrev LanfordStableChart := WienerCoeffs ≃L[ℝ] LanfordStablePoint

def lanfordReturnInStableChart (p : WienerCoeffs) (C : LanfordStableChart)
    (z : LanfordStablePoint) : LanfordStablePoint :=
  C (lanfordWeightedReturn (p+C.symm z)-p)

def lanfordStableDiagonal (lam : ℝ) (B : WienerCoeffs →L[ℝ] WienerCoeffs) :
    LanfordStablePoint →L[ℝ] LanfordStablePoint :=
  (lam • ContinuousLinearMap.fst ℝ ℝ WienerCoeffs).prod
    (B.comp (ContinuousLinearMap.snd ℝ ℝ WienerCoeffs))

theorem lanfordReturnInStableChart_hasStrictFDerivAt
    {p : WienerCoeffs} (hp : LanfordWienerDomain (lanfordUnweight p))
    {C : LanfordStableChart} {lam : ℝ} {B : WienerCoeffs →L[ℝ] WienerCoeffs}
    (hD : ∀ z, C ((lanfordReturnDerivative p) (C.symm z))=(lam*z.1,B z.2)) :
    HasStrictFDerivAt (lanfordReturnInStableChart p C) (lanfordStableDiagonal lam B) 0 := by
  let K := C.symm.toContinuousLinearMap
  have ha : p+K (0:LanfordStablePoint)=p := by rw [map_zero,add_zero]
  have hR := lanfordWeightedReturn_hasStrictFDerivAt hp
  rw [←ha] at hR
  have hT := (hR.comp 0 (K.hasStrictFDerivAt.const_add p)).sub_const p
  have h := C.toContinuousLinearMap.hasStrictFDerivAt.comp 0 hT
  rw [ha] at h
  have hh : HasStrictFDerivAt (lanfordReturnInStableChart p C)
      (C.toContinuousLinearMap.comp ((lanfordReturnDerivative p).comp K)) 0 := h
  apply hh.congr_fderiv
  apply ContinuousLinearMap.ext
  intro z
  exact hD z

theorem lanfordReturnInStableChart_iterates (p : WienerCoeffs) (C : LanfordStableChart)
    (z : LanfordStablePoint) (n : ℕ) :
    ((lanfordReturnInStableChart p C)^[n]) z =
      C (((lanfordWeightedReturn)^[n]) (p+C.symm z)-p) := by
  induction n with
  | zero => simp [Function.iterate_zero_apply]
  | succ n ih =>
    have hCancel (w : WienerCoeffs) : p+(w-p)=w := by abel
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,lanfordReturnInStableChart,
      C.symm_apply_apply,hCancel]

/-- A scalar equation for the local stable level of the actual
analytic renormalization. Its normal is nonzero. On the level,
iterates decay at least geometrically in the linear splitting chart.

This statement is in the weighted analytic coefficient space.
It does not provide a stable level on the ambient smooth maps. -/
theorem exists_lanford_analytic_stable_level :
    ∃ p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedReturn p=p ∧
      ∃ (C : LanfordStableChart) (r : ℝ) (θ : WienerCoeffs→ℝ)
        (normal : WienerCoeffs →L[ℝ] ℝ),
        0<r ∧ θ p=0 ∧ HasFDerivAt θ normal p ∧ normal≠0 ∧
        ∀ u : WienerCoeffs, ‖(C (u-p)).2‖≤((1:ℝ)/100)*r →
          ((∀ n : ℕ, ‖C ((lanfordWeightedReturn^[n]) u-p)‖≤r) ↔ θ u=0) ∧
          (θ u=0 → ∀ n : ℕ, ‖C ((lanfordWeightedReturn^[n]) u-p)‖≤(((99:ℝ)/100)^n)*r) := by
  obtain ⟨p,hp,hfix,ell,e,lam,hlam,he,hℓ0,hAe,hEll,hTail,_⟩ :=
    exists_lanford_hyperbolic_fixed_point
  have hP := lanfordUnweight_domain_of_weighted_dist hp
  have hA : fderiv ℝ lanfordWeightedReturn p=lanfordReturnDerivative p :=
    (lanfordWeightedReturn_hasFDerivAt hP).fderiv
  rw [hA] at hAe hEll hTail
  let C := wienerStableChart ell e hℓ0 he
  obtain ⟨B,hB,hD⟩ := wienerStableChart_conjugates_derivative hℓ0 he hAe hEll hTail
  have hStrict : HasStrictFDerivAt (lanfordReturnInStableChart p C)
      (lanfordStableDiagonal lam B) 0 := lanfordReturnInStableChart_hasStrictFDerivAt hP hD
  let F := lanfordReturnInStableChart p C
  let L := lanfordStableDiagonal lam B
  let H := fun z : LanfordStablePoint => F z-L z
  have hH : HasStrictFDerivAt H (0 : LanfordStablePoint →L[ℝ] LanfordStablePoint) 0 := by
    have h := hStrict.sub (L.hasStrictFDerivAt (x:=0))
    change HasStrictFDerivAt H (L-L) 0 at h
    simpa only [sub_self] using h
  have hH0 : H 0=0 := by
    simp [H,F,lanfordReturnInStableChart,hfix,L]
  obtain ⟨U,hU,hLip⟩ := hH.exists_lipschitzOnWith_of_nnnorm_lt ((1:ℝ≥0)/100)
    (by rw [nnnorm_zero]; norm_num)
  obtain ⟨d,hd,hdU⟩ := Metric.mem_nhds_iff.mp hU
  let r := d/2
  have hr : 0<r := by dsimp [r]; positivity
  have hAU (x : LanfordStablePoint) (hx : ‖x‖≤r) : x∈U := hdU <| by
    rw [Metric.mem_ball,dist_zero_right]
    dsimp [r] at hx
    linarith only [hd,hx]
  have hHLip (x y : LanfordStablePoint) (hx : ‖x‖≤r) (hy : ‖y‖≤r) :
      ‖H x-H y‖≤((1:ℝ)/100)*‖x-y‖ := by
    simpa only [NNReal.coe_div,NNReal.coe_ofNat] using
      (lipschitzOnWith_iff_norm_sub_le.mp hLip) (hAU x hx) (hAU y hy)
  have hlam' : 0<lam := by linarith only [hlam]
  have hlamB : |lam⁻¹|≤(49:ℝ)/50 := by
    rw [abs_of_pos (inv_pos.mpr hlam')]
    exact (inv_anti₀ (by norm_num : (0:ℝ)<7/2) hlam).trans (by norm_num)
  obtain ⟨ψ,hψ0,hψD,_,hGraph⟩ :=
    exists_differentiable_stableGraph hr hlam'.ne' hlamB hB hH0 hHLip hH.hasFDerivAt
  have hF : diagonalOrbitMap lam B H=F := by
    funext z
    change L z+(F z-L z)=F z
    abel
  let θ := fun u : WienerCoeffs => (C (u-p)).1-ψ (C (u-p)).2
  have hθ0 : θ p=0 := by simp [θ,hψ0]
  have hN : HasFDerivAt θ ell p := by
    have hC := C.toContinuousLinearMap.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)
    have hD₁ := (ContinuousLinearMap.fst ℝ ℝ WienerCoeffs).hasFDerivAt.comp p hC
    have hD₂ := (ContinuousLinearMap.snd ℝ ℝ WienerCoeffs).hasFDerivAt.comp p hC
    have heq : (C (p-p)).2=0 := by rw [sub_self,map_zero]; rfl
    have hψD' : HasFDerivAt ψ (0 : WienerCoeffs →L[ℝ] ℝ) ((C (p-p)).2) := heq.symm ▸ hψD
    have hψ := hψD'.comp p hD₂
    apply (hD₁.sub hψ).congr_fderiv
    apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.zero_apply,sub_zero]
    exact congrArg Prod.fst (wienerStableChart_apply ell e hℓ0 he u)
  have hn : ell≠0 := by
    intro h
    rw [h,ContinuousLinearMap.zero_apply] at he
    exact zero_ne_one he
  refine ⟨p,hp,hfix,C,r,θ,ell,hr,hθ0,hN,hn,?_⟩
  intro u hu
  let z := C (u-p)
  have hU : p+C.symm z=u := by
    change p+C.symm (C (u-p))=u
    rw [C.symm_apply_apply,add_comm,sub_add_cancel]
  have hθ : θ u=0 ↔ z.1=ψ z.2 := sub_eq_zero
  have h := hGraph z.1 z.2 hu
  rw [hF] at h
  have hEq (n : ℕ) : (F^[n]) (z.1,z.2)=C ((lanfordWeightedReturn^[n]) u-p) := by
    change ((lanfordReturnInStableChart p C)^[n]) z=_
    rw [lanfordReturnInStableChart_iterates,hU]
  simp_rw [hEq] at h
  exact ⟨h.1.trans hθ.symm,fun hz => h.2 (hθ.mp hz)⟩

#print axioms lanfordReturnInStableChart_hasStrictFDerivAt
#print axioms exists_lanford_analytic_stable_level

end
end FeigenbaumTangency
