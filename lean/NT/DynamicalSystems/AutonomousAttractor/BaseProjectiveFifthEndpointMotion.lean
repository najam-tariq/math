import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFifthClosure
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveMovingRoot

namespace AutonomousStrange.BaseProjective

open Set Filter Function
open scoped Topology
noncomputable section

def fifthHigherEndpoint (b α : ℝ) (a : Pos) (M m n q r : ℕ) (i : InitialArcLabel)
    (right : Bool) (τ : ℝ) : ℝ :=
  let S := fifthHigherArcLift b (α,a,τ) M m n q r i
  if right then sSup S else sInf S

theorem fifthHigherEndpoint_mem_and_zero (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q r L H Q P : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (hL : 120*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (hP : 120*(q+2) ≤ P+1) (i : InitialArcLabel) (right : Bool) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let s := firstHigherEndpointSeeds b i right
    let u := fifthHigherEndpoint b α a M m n q r i right τ
    FifthOverlapOrbitControl b p M m n q r L H Q P →
    u∈fourthHigherArcLift b p M m n q i ∧ firstStripDifferencePair α a s.1 s.2 r (τ,u)=0 := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := fifthHigherArcLift b p M m n q r i
  intro hc
  obtain ⟨l,uR,hl,huR,hlr,_,hS,hlz,hrz⟩ := fifthHigherArcLift_geometry b α τ hb hτ hM hm hn hq hr hL hH hQ hP i hc
  have hlS : sInf S=l := by change S=Ioo l uR at hS; rw [hS,csInf_Ioo hlr]
  have hrS : sSup S=uR := by change S=Ioo l uR at hS; rw [hS,csSup_Ioo hlr]
  have hu : fifthHigherEndpoint b α a M m n q r i right τ = if right then uR else l := by
    unfold fifthHigherEndpoint
    change (if right then sSup S else sInf S)=_
    rw [hlS,hrS]
  rw [hu]
  cases hi : i.2 <;> cases right <;>
    simp only [hi,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,firstHigherEndpointSeeds,
      firstStripDifferencePair,secondOrientedLower,secondOrientedUpper,neg_eq_zero] at hlz hrz ⊢
  · exact ⟨hl,hlz⟩
  · exact ⟨huR,hrz⟩
  · exact ⟨hl,hlz⟩
  · exact ⟨huR,hrz⟩

/-- Joint smoothness only needs the two long fibers to lie in the
genuine local angle chart at the given parameters. -/
theorem fifthStripDifferencePair_contDiffAt (b α τ u : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q r L H Q P : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (i : InitialArcLabel)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    FifthOverlapOrbitControl b p M m n q r L H Q P → u∈fourthHigherArcLift b p M m n q i →
    ContDiffAt ℝ chartSmoothOrder (firstStripDifferencePair α a x y r) (τ,u) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  intro hc hu
  obtain ⟨hfs,hbs⟩ := fifthCurves_small_on_parentClosure b α τ hb hτ hM hm hn hq hr i hx hy hc (subset_closure hu)
  exact stripDifferencePair_contDiffAt_of_chart α τ u a r x y hfs hbs

private theorem fifthStripDifferencePair_derivative_data (b α τ u : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q r L H Q P : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (hL : 120*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (hP : 120*(q+2) ≤ P+1) (i : InitialArcLabel)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let f := firstStripDifferencePair α a x y r
    FifthOverlapOrbitControl b p M m n q r L H Q P → u∈fourthHigherArcLift b p M m n q i →
    ∃ c v, (if i.2=true then Real.pi/4 ≤ v else v ≤ -Real.pi/4) ∧
      |c-1| ≤ 19*(b⁻¹)^2 ∧
      |v-BaseSine.slope (u:UnitAddCircle)| ≤ 19*(b⁻¹)^2*(2*Real.pi) ∧
      HasDerivAt (fun t => f (t,u)) c τ ∧ HasDerivAt (fun s => f (τ,s)) v u := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let f := firstStripDifferencePair α a x y r
  intro hc hu
  obtain ⟨v,hv,hsgn⟩ := fifthStrip_phase_transverse b α τ hb hτ hM hm hn hq hr hL hH hQ hP i hx hy hc hu
  obtain ⟨v',hv',hvbound⟩ := fifthStrip_difference_directional b α hb hb₀
    (hasDerivAt_id u) (hasDerivAt_const u τ) hM hm hn hq hr hL hH hQ hP hτ hx hy hc hu.2
  obtain ⟨c,hc',hcbound⟩ := fifthStrip_difference_directional b α hb hb₀
    (hasDerivAt_const τ u) (hasDerivAt_id τ) hM hm hn hq hr hL hH hQ hP hτ hx hy hc hu.2
  have hvc : HasDerivAt (fun s => f (τ,s)) v u := hv
  have hcc : HasDerivAt (fun t => f (t,u)) c τ := by
    simpa only [f,firstStripDifferencePair,firstStripGraphDifference,firstForwardStripCurve,
      firstBackwardStripCurve,forwardCurveFiber,backwardCurveFiber,id_eq] using hc'
  refine ⟨c,v,hsgn,?_,?_,hcc,hvc⟩
  · simpa only [id_eq,mul_zero,zero_add,stripKickBound,abs_zero,mul_zero,abs_one,mul_one]
      using hcbound
  · rw [hv.unique hv']
    simpa only [id_eq,mul_one,add_zero,stripKickBound,abs_zero,abs_one] using hvbound

private theorem fifthStripDifferencePair_root_unique (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q r L H Q P : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (hL : 120*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (hP : 120*(q+2) ≤ P+1) (i : InitialArcLabel)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b)
    {u v : ℝ} :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let S := fourthHigherArcLift b p M m n q i
    let f := firstStripDifferencePair α p.2.1 x y r
    FifthOverlapOrbitControl b p M m n q r L H Q P → u∈S → v∈S → f (τ,u)=0 → f (τ,v)=0 → u=v := by
  dsimp only
  intro hc hu hv hz₁ hz₂
  change firstStripGraphDifference α _ id (fun _ => τ) x y r u=0 at hz₁
  change firstStripGraphDifference α _ id (fun _ => τ) x y r v=0 at hz₂
  have hmono := fifthStrip_difference_oriented_expand b α τ hb hτ hM hm hn hq hr hL hH hQ hP i hx hy hc
  rcases lt_trichotomy u v with h | h | h
  · have hh := hmono u hu v hv h.le
    rw [hz₁,hz₂,sub_self] at hh
    exact ((mul_pos (by positivity : 0 < Real.pi/4) (sub_pos.mpr h)).not_ge hh).elim
  · exact h
  · have hh := hmono v hv u hu h.le
    rw [hz₁,hz₂,sub_self] at hh
    exact ((mul_pos (by positivity : 0 < Real.pi/4) (sub_pos.mpr h)).not_ge hh).elim

/-- The literal fifth endpoints move by the implicit derivative
of the corresponding extreme graphs. The local implicit root is
identified with the actual endpoint throughout the open parameter
domain, using the parent endpoint continuity and uniqueness. -/
theorem fifthHigherEndpoint_hasDerivAt (b α τ : ℝ) (hb : 24 ≤ b)
    {M m n q r L H Q P : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r) (hL : 120*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (hP : 120*(q+2) ≤ P+1)
    {U : Set ℝ} (hU : IsOpen U) (hτ : τ∈U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ t∈U, FifthOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),t) M m n q r L H Q P)
    (i : InitialArcLabel) (right : Bool) :
    let a := scaleAnisotropy b (by linarith)
    let e := fifthHigherEndpoint b α a M m n q r i right
    ∃ c v, (if i.2=true then Real.pi/4 ≤ v else v ≤ -Real.pi/4) ∧
      |c-1| ≤ 19*(b⁻¹)^2 ∧
      |v-BaseSine.slope (e τ:UnitAddCircle)| ≤ 19*(b⁻¹)^2*(2*Real.pi) ∧
      HasDerivAt e (-c/v) τ := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let e := fifthHigherEndpoint b α a M m n q r i right
  let s := firstHigherEndpointSeeds b i right
  let f := firstStripDifferencePair α a s.1 s.2 r
  let aL := fourthHigherEndpoint b α a M m n q i false
  let aR := fourthHigherEndpoint b α a M m n q i true
  have ht := hwin hτ
  have hc := hctrl τ hτ
  have hL' : 80*(M+2) ≤ L+1 := by omega
  have hfourth (t : ℝ) (ht : t∈U) :
      FourthOverlapOrbitControl b (α,a,t) M m n q L H Q := (hctrl t ht).earlier
  obtain ⟨hx,hy⟩ := firstHigherEndpointSeeds_mem b hb i right
  obtain ⟨hu,hz⟩ := fifthHigherEndpoint_mem_and_zero b α τ hb ht hM hm hn hq hr hL hH hQ hP i right hc
  obtain ⟨c,v,hsgn,hc',hv,hcD,hvD⟩ :=
    fifthStripDifferencePair_derivative_data b α τ (e τ) hb ht hM hm hn hq hr hL hH hQ hP i hx hy hc hu
  have hv₀ : v≠0 := by
    intro he
    rw [he] at hsgn
    split at hsgn <;> linarith only [hsgn,Real.pi_pos]
  have hparent (t : ℝ) (ht : t∈U) :
      fourthHigherArcLift b (α,a,t) M m n q i=Ioo (aL t) (aR t) := by
    let S := fourthHigherArcLift b (α,a,t) M m n q i
    obtain ⟨l,uR,_,_,hlr,_,hS,_,_⟩ :=
      fourthHigherArcLift_geometry b α t hb (hwin ht) hM hm hn hq hL' hH hQ i (hfourth t ht)
    change S=Ioo l uR at hS
    change S=Ioo (sInf S) (sSup S)
    rw [hS,csInf_Ioo hlr,csSup_Ioo hlr]
  obtain ⟨_,_,_,_,_,hDL⟩ :=
    fourthHigherEndpoint_hasDerivAt b α τ hb hM hm hn hq hL' hH hQ hU hτ hwin hfourth i false
  obtain ⟨_,_,_,_,_,hDR⟩ :=
    fourthHigherEndpoint_hasDerivAt b α τ hb hM hm hn hq hL' hH hQ hU hτ hwin hfourth i true
  have hroot (t : ℝ) (htU : t∈U) : e t∈Ioo (aL t) (aR t) ∧ f (t,e t)=0 := by
    obtain ⟨he,hez⟩ :=
      fifthHigherEndpoint_mem_and_zero b α t hb (hwin htU) hM hm hn hq hr hL hH hQ hP i right (hctrl t htU)
    exact ⟨hparent t htU ▸ he,hez⟩
  have hunique (t : ℝ) (htU : t∈U) (k : ℝ) (hk : k∈Ioo (aL t) (aR t))
      (j : ℝ) (hj : j∈Ioo (aL t) (aR t)) (hz₁ : f (t,k)=0) (hz₂ : f (t,j)=0) : k=j :=
    fifthStripDifferencePair_root_unique b α t hb (hwin htU) hM hm hn hq hr hL hH hQ hP i
      hx hy (hctrl t htU) ((hparent t htU).symm ▸ hk) ((hparent t htU).symm ▸ hj) hz₁ hz₂
  have hsmooth := fifthStripDifferencePair_contDiffAt b α τ (e τ) hb ht hM hm hn hq hr i hx hy hc hu
  exact ⟨c,v,hsgn,hc',hv,moving_parent_root_hasDerivAt hU hτ hDL.continuousAt hDR.continuousAt
    hroot hunique (hsmooth.of_le (by decide)) hcD hvD hv₀⟩

#print axioms fifthHigherEndpoint_mem_and_zero
#print axioms fifthStripDifferencePair_contDiffAt
#print axioms fifthHigherEndpoint_hasDerivAt

end
end AutonomousStrange.BaseProjective
