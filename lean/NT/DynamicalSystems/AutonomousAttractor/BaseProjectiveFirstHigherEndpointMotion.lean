import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstStripSmooth
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

namespace AutonomousStrange.BaseProjective

open Set Filter Function
open scoped Topology
noncomputable section

/-- Scalar real implicit function theorem with the two partials in the
order used by the strip comparison: twist first, then phase. -/
theorem implicitRealBranch {f : ℝ×ℝ→ℝ} {τ u c v : ℝ}
    (hf : ContDiffAt ℝ 1 f (τ,u))
    (hc : HasDerivAt (fun t => f (t,u)) c τ)
    (hv : HasDerivAt (fun s => f (τ,s)) v u) (hv₀ : v≠0) :
    ∃ ψ, ψ τ=u ∧ HasDerivAt ψ (-c/v) τ ∧ ∀ᶠ t in 𝓝 τ, f (t,ψ t)=f (τ,u) := by
  let D := fderiv ℝ f (τ,u)
  have hD : HasStrictFDerivAt f D (τ,u) := hf.hasStrictFDerivAt one_ne_zero
  have h₁ : D (1,0)=c := by
    have hp : HasDerivAt (fun t : ℝ => (t,u)) (1,0) τ :=
      (hasDerivAt_id τ).prodMk (hasDerivAt_const τ u)
    exact (hD.hasFDerivAt.comp_hasDerivAt_of_eq τ hp rfl).unique hc
  have h₂ : D (0,1)=v := by
    have hp : HasDerivAt (fun t : ℝ => (τ,t)) (0,1) u :=
      (hasDerivAt_const u τ).prodMk (hasDerivAt_id u)
    exact (hD.hasFDerivAt.comp_hasDerivAt_of_eq u hp rfl).unique hv
  let B := D ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  let C := v⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hB (s : ℝ) : B s=v*s := by
    have hB₁ : B 1=v := h₂
    calc
      B s = B (s • (1:ℝ)) := by simp
      _ = s • B 1 := B.map_smul s 1
      _ = v*s := by rw [hB₁,smul_eq_mul,mul_comm]
  have hBC : B ∘L C = ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext (fun s => ?_)
    change B (v⁻¹*s)=s
    rw [hB,← mul_assoc,mul_inv_cancel₀ hv₀,one_mul]
  have hCB : C ∘L B = ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext (fun s => ?_)
    change v⁻¹*B s=s
    rw [hB,← mul_assoc,inv_mul_cancel₀ hv₀,one_mul]
  have hi : B.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hBC hCB
  have hC : B.inverse=C := ContinuousLinearMap.inverse_eq hBC hCB
  let ψ := hD.implicitFunctionOfProdDomain hi
  have hψ : ψ τ=u := (hD.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi).self_of_nhds.mp rfl
  have hd := (hD.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).hasFDerivAt.hasDerivAt
  have hd' : HasDerivAt ψ (-c/v) τ := by
    change HasDerivAt ψ (-(B.inverse (D (1,0)))) τ at hd
    rw [hC,h₁] at hd
    convert hd using 1
    change -c/v= -(v⁻¹*c)
    ring
  exact ⟨ψ,hψ,hd',hD.eventually_apply_implicitFunctionOfProdDomain hi⟩

/-- A matched pair of fixed seed curves gives a local root with phase
velocity minus the twist derivative divided by the phase derivative. -/
theorem firstStripDifferencePair_local_root (b α τ u : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel)
    (hu : (u:UnitAddCircle)∈initialArc (initialBandRadius b) τ i)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let f := firstStripDifferencePair α (scaleAnisotropy b (by linarith)) x y M
    ∃ c v ψ, ψ τ=u ∧
      (if i.2=true then Real.pi/4≤v else v≤ -Real.pi/4) ∧
      |c-1|≤10*(b⁻¹)^2 ∧
      |v-BaseSine.slope (u:UnitAddCircle)|≤10*(b⁻¹)^2*(2*Real.pi) ∧
      HasDerivAt ψ (-c/v) τ ∧ ∀ᶠ t in 𝓝 τ, f (t,ψ t)=f (τ,u) := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let f := firstStripDifferencePair α a x y M
  have hu' : (u:UnitAddCircle)∈firstCritical b τ := by
    rw [firstCritical_four_arcs b τ hb hτ]
    exact mem_iUnion.mpr ⟨i,hu⟩
  obtain ⟨v,hv,hsgn⟩ := firstStripGraphDifference_phase_transverse b α τ hb hτ hNR hM i hu hx hy
  obtain ⟨v',hv',hvbound⟩ := firstStripGraphDifference_directional b hb hb₀ α
    (hasDerivAt_id u) (hasDerivAt_const u τ) hx hy hM hτ hu' hNR
  obtain ⟨c,hc,hcbound⟩ := firstStripGraphDifference_directional b hb hb₀ α
    (hasDerivAt_const τ u) (hasDerivAt_id τ) hx hy hM hτ hu' hNR
  have hv₀ : v≠0 := by
    intro he
    rw [he] at hsgn
    split at hsgn <;> linarith only [hsgn,Real.pi_pos]
  have hvc : HasDerivAt (fun s => f (τ,s)) v u := hv
  have hcc : HasDerivAt (fun t => f (t,u)) c τ := by
    simpa only [f,firstStripDifferencePair,firstStripGraphDifference,firstForwardStripCurve,
      firstBackwardStripCurve,forwardCurveFiber,backwardCurveFiber,id_eq] using hc
  obtain ⟨ψ,hψ,hD,hEq⟩ := implicitRealBranch
    ((firstStripDifferencePair_contDiffAt b α τ u hb hτ hM hNR hu' hx hy).of_le (by decide))
      hcc hvc hv₀
  refine ⟨c,v,ψ,hψ,hsgn,?_,?_,hD,hEq⟩
  · simpa only [id_eq,mul_zero,zero_add,stripKickBound,abs_zero,mul_zero,abs_one,mul_one]
      using hcbound
  · rw [hv.unique hv']
    simpa only [id_eq,mul_one,add_zero,stripKickBound,abs_zero,abs_one] using hvbound

/-- An actual endpoint, in the distinguished lift of its initial arc. -/
def firstHigherEndpoint (b α : ℝ) (a : Pos) (M : ℕ) (i : InitialArcLabel)
    (right : Bool) (τ : ℝ) : ℝ :=
  let S := firstHigherArcLift b (α,a,τ) M i
  if right then sSup S else sInf S

/-- The fixed edge pair defining an endpoint, with the roles interchanged
on the falling branches. -/
def firstHigherEndpointSeeds (b : ℝ) (i : InitialArcLabel) (right : Bool) :
    UnitAddCircle × UnitAddCircle :=
  if right=i.2 then ((halfAngleCut b⁻¹:ℝ),(halfAngleCut ((b⁻¹)^3):ℝ))
  else ((1-halfAngleCut b⁻¹:ℝ),(-halfAngleCut ((b⁻¹)^3):ℝ))

theorem firstHigherEndpointSeeds_mem (b : ℝ) (hb : 24 ≤ b) (i : InitialArcLabel) (right : Bool) :
    (firstHigherEndpointSeeds b i right).1∈firstContracting b ∧
    (firstHigherEndpointSeeds b i right).2∈firstExpanding b := by
  obtain ⟨hlc,hrc,hle,hre⟩ := extremeSeed_membership b hb
  unfold firstHigherEndpointSeeds
  split
  · exact ⟨hlc,hre⟩
  · exact ⟨hrc,hle⟩

theorem firstHigherEndpoint_mem_and_zero (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel) (right : Bool) :
    let a := scaleAnisotropy b (by linarith)
    let s := firstHigherEndpointSeeds b i right
    let u := firstHigherEndpoint b α a M i right τ
    u∈initialPhaseLift b τ i ∧ firstStripDifferencePair α a s.1 s.2 M (τ,u)=0 := by
  obtain ⟨⟨hl,hr⟩,hs⟩ := firstHigherArcLift_endpoints_extreme_roots b α τ hb hτ hM hNR i
  cases hi : i.2 <;> cases right <;>
    simp only [hi,Bool.false_eq_true,if_false,if_true,firstHigherEndpoint,firstHigherEndpointSeeds,
      firstStripDifferencePair] at hs ⊢
  · exact ⟨hl,hs.1⟩
  · exact ⟨hr,hs.2⟩
  · exact ⟨hl,hs.1⟩
  · exact ⟨hr,hs.2⟩

private theorem firstStripDifferencePair_root_unique (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b)
    {u v : ℝ} (hu : u∈initialPhaseLift b τ i) (hv : v∈initialPhaseLift b τ i)
    (hz₁ : firstStripDifferencePair α (scaleAnisotropy b (by linarith)) x y M (τ,u)=0)
    (hz₂ : firstStripDifferencePair α (scaleAnisotropy b (by linarith)) x y M (τ,v)=0) :
    u=v := by
  change firstStripGraphDifference α _ id (fun _ => τ) x y M u=0 at hz₁
  change firstStripGraphDifference α _ id (fun _ => τ) x y M v=0 at hz₂
  have h := firstStripGraphDifference_expand b α τ hb hτ hM hNR i hx hy u hu v hv
  rw [hz₁,hz₂,sub_self,abs_zero] at h
  have ha : |v-u|≤0 := nonpos_of_mul_nonpos_right h (by positivity)
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ha (abs_nonneg _)))).symm

/-- The literal infimum or supremum endpoint is differentiable at
every twist in an open region of initial no-short-return parameters. -/
theorem firstHigherEndpoint_hasDerivAt (b α τ : ℝ) (hb : 24 ≤ b)
    {M : ℕ} (hM : 0 < M) {U : Set ℝ} (hU : IsOpen U)
    (hτ : τ∈U) (hwin : U ⊆ initialTwistWindow)
    (hret : ∀ t∈U, initialNoShortReturn b t (α:UnitAddCircle) M)
    (i : InitialArcLabel) (right : Bool) :
    let a := scaleAnisotropy b (by linarith)
    let e := firstHigherEndpoint b α a M i right
    ∃ c v, (if i.2=true then Real.pi/4≤v else v≤ -Real.pi/4) ∧
      |c-1|≤10*(b⁻¹)^2 ∧
      |v-BaseSine.slope (e τ:UnitAddCircle)|≤10*(b⁻¹)^2*(2*Real.pi) ∧
      HasDerivAt e (-c/v) τ := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let e := firstHigherEndpoint b α a M i right
  let s := firstHigherEndpointSeeds b i right
  let f := firstStripDifferencePair α a s.1 s.2 M
  have ht := hwin hτ
  have hn := hret τ hτ
  obtain ⟨hx,hy⟩ := firstHigherEndpointSeeds_mem b hb i right
  obtain ⟨hu,hz⟩ := firstHigherEndpoint_mem_and_zero b α τ hb ht hM hn i right
  have hu' : (e τ:UnitAddCircle)∈initialArc (initialBandRadius b) τ i := ⟨e τ,hu,rfl⟩
  obtain ⟨c,v,ψ,hψ,hsgn,hc,hv,hD,hroot⟩ :=
    firstStripDifferencePair_local_root b α τ (e τ) hb ht hM hn i hu' hx hy
  have hδ := initialBandRadius_pos_le hb
  have hc₀ := (initialEndpoint_hasDerivAt hδ.1.le hδ.2 ht i false).continuousAt
  have hc₁ := (initialEndpoint_hasDerivAt hδ.1.le hδ.2 ht i true).continuousAt
  have hLeft : ∀ᶠ t in 𝓝 τ, initialEndpoint (initialBandRadius b) t i false < ψ t :=
    hc₀.eventually_lt hD.continuousAt (hψ ▸ hu.1)
  have hRight : ∀ᶠ t in 𝓝 τ, ψ t < initialEndpoint (initialBandRadius b) t i true :=
    hD.continuousAt.eventually_lt hc₁ (hψ ▸ hu.2)
  have hEq : e =ᶠ[𝓝 τ] ψ := by
    filter_upwards [hU.mem_nhds hτ,hLeft,hRight,hroot] with t ht' hl hr hrt
    obtain ⟨het,hzt⟩ := firstHigherEndpoint_mem_and_zero b α t hb (hwin ht') hM (hret t ht') i right
    exact firstStripDifferencePair_root_unique b α t hb (hwin ht') hM (hret t ht') i hx hy
      het ⟨hl,hr⟩ hzt (hrt.trans hz)
  exact ⟨c,v,hsgn,hc,hv,hD.congr_of_eventuallyEq hEq⟩

#print axioms firstStripDifferencePair_local_root
#print axioms firstHigherEndpoint_mem_and_zero
#print axioms firstHigherEndpoint_hasDerivAt

end
end AutonomousStrange.BaseProjective
