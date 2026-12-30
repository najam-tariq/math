import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthClosure

namespace AutonomousStrange.BaseProjective

open Set Filter Function
open scoped Topology
noncomputable section

def fourthHigherEndpoint (b α : ℝ) (a : Pos) (M m n q : ℕ) (i : InitialArcLabel)
    (right : Bool) (τ : ℝ) : ℝ :=
  let S := fourthHigherArcLift b (α,a,τ) M m n q i
  if right then sSup S else sInf S

theorem fourthHigherEndpoint_mem_and_zero (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (i : InitialArcLabel) (right : Bool) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let s := firstHigherEndpointSeeds b i right
    let u := fourthHigherEndpoint b α a M m n q i right τ
    FourthOverlapOrbitControl b p M m n q L H Q →
    u∈thirdHigherArcLift b p M m n i ∧ firstStripDifferencePair α a s.1 s.2 q (τ,u)=0 := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := fourthHigherArcLift b p M m n q i
  intro hc
  obtain ⟨l,r,hl,hr,hlr,_,hS,hlz,hrz⟩ := fourthHigherArcLift_geometry b α τ hb hτ hM hm hn hq hL hH hQ i hc
  have hlS : sInf S=l := by change S=Ioo l r at hS; rw [hS,csInf_Ioo hlr]
  have hrS : sSup S=r := by change S=Ioo l r at hS; rw [hS,csSup_Ioo hlr]
  have hu : fourthHigherEndpoint b α a M m n q i right τ = if right then r else l := by
    unfold fourthHigherEndpoint
    change (if right then sSup S else sInf S)=_
    rw [hlS,hrS]
  rw [hu]
  cases hi : i.2 <;> cases right <;>
    simp only [hi,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,firstHigherEndpointSeeds,
      firstStripDifferencePair,secondOrientedLower,secondOrientedUpper,neg_eq_zero] at hlz hrz ⊢
  · exact ⟨hl,hlz⟩
  · exact ⟨hr,hrz⟩
  · exact ⟨hl,hlz⟩
  · exact ⟨hr,hrz⟩

/-- Joint smoothness only needs the two long fibers to lie in the
genuine local angle chart at the given parameters. -/
theorem fourthStripDifferencePair_contDiffAt (b α τ u : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (i : InitialArcLabel)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    FourthOverlapOrbitControl b p M m n q L H Q → u∈thirdHigherArcLift b p M m n i →
    ContDiffAt ℝ chartSmoothOrder (firstStripDifferencePair α a x y q) (τ,u) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let z : ℝ×ℝ := (τ,u)
  let rF (z : ℝ×ℝ) := z.2-((q-1:ℕ):ℝ)*α
  let rB (z : ℝ×ℝ) := z.2+((q+1:ℕ):ℝ)*α
  intro hc hu
  have hrF : ContDiffAt ℝ chartSmoothOrder rF z := contDiffAt_snd.sub contDiffAt_const
  have hrB : ContDiffAt ℝ chartSmoothOrder rB z := contDiffAt_snd.add contDiffAt_const
  have hτ' : ContDiffAt ℝ chartSmoothOrder (Prod.fst : ℝ×ℝ→ℝ) z := contDiffAt_fst
  have hF := smoothAngleAt_forward_iterate α a hrF hτ' x q
  have hB := smoothAngleAt_backward_iterate α a hrB hτ' y q
  obtain ⟨hfs,hbs⟩ := fourthCurves_small_on_parentClosure b α τ hb hτ hM hm hn hq i hx hy hc (subset_closure hu)
  exact (hF.smallAngleLift_contDiffAt hfs).sub (hB.smallAngleLift_contDiffAt hbs)

private theorem fourthStripDifferencePair_local_root (b α τ u : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (i : InitialArcLabel)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let f := firstStripDifferencePair α a x y q
    FourthOverlapOrbitControl b p M m n q L H Q → u∈thirdHigherArcLift b p M m n i →
    ∃ c v ψ, ψ τ=u ∧ (if i.2=true then Real.pi/4 ≤ v else v ≤ -Real.pi/4) ∧
      |c-1| ≤ 19*(b⁻¹)^2 ∧
      |v-BaseSine.slope (u:UnitAddCircle)| ≤ 19*(b⁻¹)^2*(2*Real.pi) ∧
      HasDerivAt ψ (-c/v) τ ∧ ∀ᶠ t in 𝓝 τ, f (t,ψ t)=f (τ,u) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let f := firstStripDifferencePair α a x y q
  intro hc hu
  obtain ⟨v,hv,hsgn⟩ := fourthStrip_phase_transverse b α τ hb hτ hM hm hn hq hL hH hQ i hx hy hc hu
  obtain ⟨v',hv',hvbound⟩ := fourthStrip_difference_directional b α hb hb₀
    (hasDerivAt_id u) (hasDerivAt_const u τ) hM hm hn hq hL hH hQ hτ hx hy hc hu.2
  obtain ⟨c,hc',hcbound⟩ := fourthStrip_difference_directional b α hb hb₀
    (hasDerivAt_const τ u) (hasDerivAt_id τ) hM hm hn hq hL hH hQ hτ hx hy hc hu.2
  have hv₀ : v≠0 := by
    intro he
    rw [he] at hsgn
    split at hsgn <;> linarith only [hsgn,Real.pi_pos]
  have hvc : HasDerivAt (fun s => f (τ,s)) v u := hv
  have hcc : HasDerivAt (fun t => f (t,u)) c τ := by
    simpa only [f,firstStripDifferencePair,firstStripGraphDifference,firstForwardStripCurve,
      firstBackwardStripCurve,forwardCurveFiber,backwardCurveFiber,id_eq] using hc'
  obtain ⟨ψ,hψ,hD,hEq⟩ := implicitRealBranch
    ((fourthStripDifferencePair_contDiffAt b α τ u hb hτ hM hm hn hq i hx hy hc hu).of_le (by decide))
      hcc hvc hv₀
  refine ⟨c,v,ψ,hψ,hsgn,?_,?_,hD,hEq⟩
  · simpa only [id_eq,mul_zero,zero_add,stripKickBound,abs_zero,mul_zero,abs_one,mul_one]
      using hcbound
  · rw [hv.unique hv']
    simpa only [id_eq,mul_one,add_zero,stripKickBound,abs_zero,abs_one] using hvbound

private theorem fourthStripDifferencePair_root_unique (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (i : InitialArcLabel)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b)
    {u v : ℝ} :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let S := thirdHigherArcLift b p M m n i
    let f := firstStripDifferencePair α p.2.1 x y q
    FourthOverlapOrbitControl b p M m n q L H Q → u∈S → v∈S → f (τ,u)=0 → f (τ,v)=0 → u=v := by
  dsimp only
  intro hc hu hv hz₁ hz₂
  change firstStripGraphDifference α _ id (fun _ => τ) x y q u=0 at hz₁
  change firstStripGraphDifference α _ id (fun _ => τ) x y q v=0 at hz₂
  have hmono := fourthStrip_difference_oriented_expand b α τ hb hτ hM hm hn hq hL hH hQ i hx hy hc
  rcases lt_trichotomy u v with h | h | h
  · have hh := hmono u hu v hv h.le
    rw [hz₁,hz₂,sub_self] at hh
    exact ((mul_pos (by positivity : 0 < Real.pi/4) (sub_pos.mpr h)).not_ge hh).elim
  · exact h
  · have hh := hmono v hv u hu h.le
    rw [hz₁,hz₂,sub_self] at hh
    exact ((mul_pos (by positivity : 0 < Real.pi/4) (sub_pos.mpr h)).not_ge hh).elim

/-- The literal fourth endpoints move by the implicit derivative
of the corresponding extreme graphs. The local implicit root is
identified with the actual endpoint throughout the open parameter
domain, using the parent endpoint continuity and uniqueness. -/
theorem fourthHigherEndpoint_hasDerivAt (b α τ : ℝ) (hb : 24 ≤ b)
    {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1)
    {U : Set ℝ} (hU : IsOpen U) (hτ : τ∈U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ t∈U, FourthOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),t) M m n q L H Q)
    (i : InitialArcLabel) (right : Bool) :
    let a := scaleAnisotropy b (by linarith)
    let e := fourthHigherEndpoint b α a M m n q i right
    ∃ c v, (if i.2=true then Real.pi/4 ≤ v else v ≤ -Real.pi/4) ∧
      |c-1| ≤ 19*(b⁻¹)^2 ∧
      |v-BaseSine.slope (e τ:UnitAddCircle)| ≤ 19*(b⁻¹)^2*(2*Real.pi) ∧
      HasDerivAt e (-c/v) τ := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let e := fourthHigherEndpoint b α a M m n q i right
  let s := firstHigherEndpointSeeds b i right
  let f := firstStripDifferencePair α a s.1 s.2 q
  let aL := thirdHigherEndpoint b α a M m n i false
  let aR := thirdHigherEndpoint b α a M m n i true
  have ht := hwin hτ
  have hc := hctrl τ hτ
  have hH' : 80*(m+2) ≤ H+1 := by omega
  have hthird (t : ℝ) (ht : t∈U) :
      ThirdOverlapOrbitControl b (α,a,t) M m n L H := (hctrl t ht).earlier
  obtain ⟨hx,hy⟩ := firstHigherEndpointSeeds_mem b hb i right
  obtain ⟨hu,hz⟩ := fourthHigherEndpoint_mem_and_zero b α τ hb ht hM hm hn hq hL hH hQ i right hc
  obtain ⟨c,v,ψ,hψ,hsgn,hc',hv,hD,hroot⟩ :=
    fourthStripDifferencePair_local_root b α τ (e τ) hb ht hM hm hn hq hL hH hQ i hx hy hc hu
  have hparent (t : ℝ) (ht : t∈U) :
      thirdHigherArcLift b (α,a,t) M m n i=Ioo (aL t) (aR t) := by
    let S := thirdHigherArcLift b (α,a,t) M m n i
    obtain ⟨l,r,_,_,hlr,_,hS,_,_⟩ :=
      thirdHigherArcLift_geometry b α t hb (hwin ht) hM hm hn hL hH' i (hthird t ht)
    change S=Ioo l r at hS
    change S=Ioo (sInf S) (sSup S)
    rw [hS,csInf_Ioo hlr,csSup_Ioo hlr]
  have hu' : e τ∈Ioo (aL τ) (aR τ) := hparent τ hτ ▸ hu
  obtain ⟨_,_,_,_,_,hDL⟩ := thirdHigherEndpoint_hasDerivAt b α τ hb hM hm hn hL hH' hU hτ hwin hthird i false
  obtain ⟨_,_,_,_,_,hDR⟩ := thirdHigherEndpoint_hasDerivAt b α τ hb hM hm hn hL hH' hU hτ hwin hthird i true
  have hLeft : ∀ᶠ t in 𝓝 τ, aL t < ψ t :=
    hDL.continuousAt.eventually_lt hD.continuousAt (hψ ▸ hu'.1)
  have hRight : ∀ᶠ t in 𝓝 τ, ψ t < aR t :=
    hD.continuousAt.eventually_lt hDR.continuousAt (hψ ▸ hu'.2)
  have hEq : e =ᶠ[𝓝 τ] ψ := by
    filter_upwards [hU.mem_nhds hτ,hLeft,hRight,hroot] with t htU hl hr htroot
    obtain ⟨he,hz'⟩ := fourthHigherEndpoint_mem_and_zero b α t hb (hwin htU) hM hm hn hq hL hH hQ i right (hctrl t htU)
    have hp' : ψ t∈thirdHigherArcLift b (α,a,t) M m n i := by rw [hparent t htU]; exact ⟨hl,hr⟩
    exact fourthStripDifferencePair_root_unique b α t hb (hwin htU) hM hm hn hq hL hH hQ i hx hy (hctrl t htU)
      he hp' hz' (htroot.trans hz)
  exact ⟨c,v,hsgn,hc',hv,hD.congr_of_eventuallyEq hEq⟩

#print axioms fourthHigherEndpoint_mem_and_zero
#print axioms fourthStripDifferencePair_contDiffAt
#print axioms fourthHigherEndpoint_hasDerivAt

end
end AutonomousStrange.BaseProjective
