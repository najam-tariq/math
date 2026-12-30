import NT.RandomGraphs.Analyticity.Roots

namespace BJR
open Set Filter
open scoped Topology ContDiff
noncomputable section

theorem realLinear_invertible {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  have he : ∀ x : ℝ, L x = x * L 1 := fun x => by
    nth_rw 1 [← mul_one x]
    exact L.map_smul x (1:ℝ)
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℝ (L 1)⁻¹)
  · apply ContinuousLinearMap.ext
    intro x
    change L (x * (L 1)⁻¹) = x
    rw [he]
    field_simp
  · apply ContinuousLinearMap.ext
    intro x
    change L x * (L 1)⁻¹ = x
    rw [he]
    field_simp

/-- A convenient scalar-output implicit function on a product with a real last coordinate. -/
theorem scalar_implicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E × ℝ → ℝ} {p : E} {r d : ℝ} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hF : ContDiffAt ℝ n F (p,r))
    (hd : HasDerivAt (fun t => F (p,t)) d r) (hd0 : d ≠ 0) :
    ∃ g : E → ℝ, g p = r ∧ ContDiffAt ℝ n g p ∧ (∀ᶠ q in 𝓝 p, F (q,g q) = F (p,r)) := by
  have hp : HasDerivAt (fun t : ℝ => (p,t)) (0,1) r := by
    exact (hasDerivAt_const r p).prodMk (hasDerivAt_id r)
  have hD := (hF.differentiableAt hn).hasFDerivAt.comp_hasDerivAt r hp
  have he : (fderiv ℝ F (p,r)) (0,1) = d := hD.unique hd
  have hI : (fderiv ℝ F (p,r) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply realLinear_invertible
    change fderiv ℝ F (p,r) (0,1) ≠ 0
    rwa [he]
  exact ⟨hF.implicitFunction hn hI, hF.implicitFunction_apply_self hn hI,
    hF.contDiffAt_implicitFunction hn hI, hF.eventually_apply_implicitFunction hn hI⟩

theorem leafRoot_smooth {b : ℝ} (hb : 0<b) (hb' : b≤1/256)
    {p : ℝ × ℝ} (hp : p∈domain) {n : WithTop ℕ∞} (hn : n ≠ 0) :
    ContDiffAt ℝ n (leafRoot b) p := by
  obtain ⟨hr,he⟩ := leaf_spec hb hb' hp
  have hr1 : leafRoot b p < 1 := hr.2.trans (by norm_num)
  have hd : HasDerivAt (fun t => leafGap b (p,t)) (slope b p) (leafRoot b p) := by
    have h := ((hazard_deriv hr1).sub ((hasDerivAt_id (leafRoot b p)).const_mul p.1)).sub_const
      (p.1*b*p.2)
    simpa [leafGap,slope, Pi.sub_apply] using h
  obtain ⟨g,hg,hgSmooth,hgEq⟩ :=
    scalar_implicit hn (leafGap_smooth b p hr1) hd (leaf_slope hb hb' hp).1.ne'
  have hS : ∀ᶠ q in 𝓝 p, g q ∈ Ioo (0:ℝ) 1 := by
    apply hgSmooth.continuousAt
    rw [hg]
    exact Ioo_mem_nhds hr.1 hr1
  have hEq : g =ᶠ[𝓝 p] leafRoot b := by
    filter_upwards [domain_open.mem_nhds hp,hS,hgEq] with q hq hR hE
    exact leaf_root_eq hb hb' hq hR (hE.trans he)
  exact hgSmooth.congr_of_eventuallyEq hEq.symm

#print axioms leafRoot_smooth
end
end BJR
