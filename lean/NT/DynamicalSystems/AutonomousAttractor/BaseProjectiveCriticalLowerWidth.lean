import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveScheduledBaseWindows

namespace AutonomousStrange.BaseProjective

open Set Function
open scoped BigOperators Topology ENNReal
noncomputable section

/-- Every inverse step has seed derivative at least b⁻⁴, even
outside the expanding band. Multiplying gives a quantitative
version of the usual positive seed derivative. -/
theorem backwardSeed_deriv_lower (b α τ : ℝ) (hb₀ : 0 < b) (hb : 1 ≤ b)
    (θ : UnitAddCircle) (n : ℕ) (u : ℝ) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
    ∃ d, ((b⁻¹)^4)^n ≤ d ∧
      HasCircleDerivAt (fun s : ℝ => (((baseReturn p).symm^[n]) (θ,(s:UnitAddCircle))).2) d u := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  induction n with
  | zero => exact ⟨1,by simp,HasCircleDerivAt.of_real (hasDerivAt_id u)⟩
  | succ n ih =>
    obtain ⟨d,hd,hD⟩ := ih
    let q := backPhaseOrbit p θ (n+1)
    obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective q
    let G (s : ℝ) := (((baseReturn p).symm^[n]) (θ,(s:UnitAddCircle))).2
    obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (fiberBackward p q (G u))
    have hrep : fiberBackward (α,a,τ) (r:UnitAddCircle) (G u)=(v:UnitAddCircle) := by
      rw [show (r:UnitAddCircle)=q from hr]
      exact hv.symm
    have h := firstFiberBackward_curve_deriv α a (hasDerivAt_const u r) (hasDerivAt_const u τ) hD hrep
    simp only [mul_zero,add_zero,sub_zero] at h
    have he : (fun s : ℝ => (((baseReturn (α,a,τ)).symm^[n+1]) (θ,(s:UnitAddCircle))).2) =
        (fun s => fiberBackward (α,a,τ) (r:UnitAddCircle) (G s)) := by
      funext s
      rw [baseReturn_symm_succ_fiber,show (r:UnitAddCircle)=q from hr]
    rw [he]
    refine ⟨(stretchJacobian a v)⁻¹*d,?_,h⟩
    have hl : (b⁻¹)^4 ≤ (stretchJacobian a v)⁻¹ := by
      simpa only [inv_pow] using
        inv_anti₀ (stretchJacobian_pos a v) (stretchJacobians_global b hb₀ hb v).1
    rw [pow_succ']
    exact mul_le_mul hl hd (by positivity) (inv_nonneg.mpr (stretchJacobian_pos a v).le)

def expandingHalfWidth (b : ℝ) : ℝ := halfAngleCut ((b⁻¹)^3)

theorem expandingHalfWidth_pos (b : ℝ) (hb : 1 < b) : 0 < expandingHalfWidth b := by
  have hi : 0<b⁻¹ := inv_pos.mpr (by linarith)
  have hi₁ : b⁻¹≤1 := inv_le_one_of_one_le₀ hb.le
  have h₁ : (b⁻¹)^3≤1 := pow_le_one₀ hi.le hi₁
  unfold expandingHalfWidth halfAngleCut
  apply div_pos _ Real.pi_pos
  have hr := Real.strictMonoOn_arcsin (show (0:ℝ)∈Icc (-1:ℝ) 1 by norm_num)
    (show (b⁻¹)^3∈Icc (-1:ℝ) 1 from ⟨by linarith only [pow_nonneg hi.le 3],h₁⟩)
    (pow_pos hi 3)
  rwa [Real.arcsin_zero] at hr

/-- In the checked short chart, the backward strip's two edge
graphs are separated by at least their initial gap times b⁻⁴ⁿ. -/
theorem backwardStrip_edge_gap (b α τ : ℝ) (hb₀ : 0 < b) (hb : 1 < b) (u : ℝ) (n : ℕ)
    (hchart : ∀ y∈firstExpanding b, dist (firstBackwardStripCurve α (scaleAnisotropy b hb₀)
      id (fun _ => τ) y n u) 0 < 1/4) :
    let e := expandingHalfWidth b
    let B (y : ℝ) := smallAngleLift (firstBackwardStripCurve α (scaleAnisotropy b hb₀)
      id (fun _ => τ) (y:UnitAddCircle) n u)
    2*e*((b⁻¹)^4)^n ≤ B e-B (-e) := by
  dsimp only
  let e := expandingHalfWidth b
  let a := scaleAnisotropy b hb₀
  let B (y : ℝ) := smallAngleLift (firstBackwardStripCurve α a id (fun _ => τ) (y:UnitAddCircle) n u)
  have he := expandingHalfWidth_pos b hb
  have hDeriv (s : ℝ) (hs : s∈Icc (-e) e) :
      ∃ d, ((b⁻¹)^4)^n ≤ d ∧ HasDerivAt B d s := by
    obtain ⟨d,hd,hD⟩ := backwardSeed_deriv_lower b α τ hb₀ hb.le
      ((u+((n+1:ℕ):ℝ)*α:ℝ):UnitAddCircle) n s
    have hs' : (s:UnitAddCircle)∈firstExpanding b := (firstScale_arc_realization b hb).1 ▸ ⟨s,hs,rfl⟩
    exact ⟨d,hd,hD.smallAngleLift (hchart _ hs')⟩
  have he' : -e≤e := by linarith
  have h := (convex_Icc (-e) e).mul_sub_le_image_sub_of_le_deriv (f := B) (C := ((b⁻¹)^4)^n)
    (fun s hs => (hDeriv s hs).choose_spec.2.continuousAt.continuousWithinAt)
    (fun s hs => (hDeriv s (interior_subset hs)).choose_spec.2.differentiableAt.differentiableWithinAt)
    (fun s hs => (hDeriv s (interior_subset hs)).choose_spec.2.deriv.symm ▸
      (hDeriv s (interior_subset hs)).choose_spec.1)
    (-e) (left_mem_Icc.mpr he') e (right_mem_Icc.mpr he') he'
  exact (by ring : 2*e*((b⁻¹)^4)^n=((b⁻¹)^4)^n*(e-(-e))).le.trans h

/-- The difference between the two extreme graphs is at least
the backward-edge gap: the forward edge gap adds to it. -/
theorem strip_extreme_gap_lower (b α τ : ℝ) (hb₀ : 0 < b) (hb : 1 < b) (u : ℝ) (n : ℕ)
    (hchart : ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
      dist (firstForwardStripCurve α (scaleAnisotropy b hb₀) id (fun _ => τ) x n u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α (scaleAnisotropy b hb₀) id (fun _ => τ) y n u) 0 < 1/4) :
    let a := scaleAnisotropy b hb₀
    2*expandingHalfWidth b*((b⁻¹)^4)^n ≤
      firstStripUpperDiff b α a id (fun _ => τ) n u-firstStripLowerDiff b α a id (fun _ => τ) n u := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  let s := halfAngleCut b⁻¹
  let F (x : ℝ) := smallAngleLift (firstForwardStripCurve α a id (fun _ => τ) (x:UnitAddCircle) n u)
  let B (y : ℝ) := smallAngleLift (firstBackwardStripCurve α a id (fun _ => τ) (y:UnitAddCircle) n u)
  have hs : s≤1-s := by
    have h : s≤1/2 := (halfAngleCut_mem (inv_nonneg.mpr hb₀.le)).2
    linarith
  have hF := (strip_seed_lifts_strictMono b α τ a hb u hchart).1.monotoneOn
    (show s∈contractingSeedLift b from left_mem_Icc.mpr hs)
    (show 1-s∈contractingSeedLift b from right_mem_Icc.mpr hs) hs
  have hF' : F s≤F (1-s) := hF
  have hx := interior_subset (firstContracting_half_interior b hb)
  have hB := backwardStrip_edge_gap b α τ hb₀ hb u n (fun y hy => (hchart _ hx y hy).2)
  change 2*expandingHalfWidth b*((b⁻¹)^4)^n ≤ B (expandingHalfWidth b)-B (-expandingHalfWidth b) at hB
  change _≤(F (1-s)-B (-expandingHalfWidth b))-(F s-B (expandingHalfWidth b))
  linarith only [hB,hF']

theorem TerminalOverlapStage.oriented_lower_deriv_bound
    {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ u : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {previous parent : Set UnitAddCircle} {split n : ℕ} (hn : 0 < n)
    (hratio : (∑ i, ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ)) ≤ 1/30)
    (i : InitialArcLabel) (hu : (u:UnitAddCircle)∈parent) :
    let a := scaleAnisotropy b hb₀
    let p : Parameter := (α,a,τ)
    TerminalOverlapStage b p level size horizon previous parent split n →
    (∀ x∈firstContracting b, ∀ y∈firstExpanding b,
      dist (firstForwardStripCurve α a id (fun _ => τ) x n u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y n u) 0 < 1/4) →
    ∃ d, HasDerivAt (secondOrientedLower b α a τ n i) d u ∧ |d| ≤ 4*Real.pi := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  intro hs hchart
  have hD (x y : UnitAddCircle) (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
      ∃ d, HasDerivAt (firstStripGraphDifference α a id (fun _ => τ) x y n) d u ∧ |d|≤4*Real.pi := by
    obtain ⟨hF,hB⟩ := hchart x hx y hy
    obtain ⟨d,hd,he⟩ := TerminalOverlapStage.directional_difference b α hb hb₀
      (hasDerivAt_id u) (hasDerivAt_const u τ) hn hratio hx hy hs hu hF hB
    simp only [id_eq,mul_one,add_zero,stripKickBound,abs_one,abs_zero] at he
    have hInv : b⁻¹≤(1/24:ℝ) := by
      rw [one_div]
      exact inv_anti₀ (by norm_num : (0:ℝ)<24) hb
    have hh := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr hb₀.le) hInv 2) (show 0 ≤ 2*Real.pi from by positivity)
    have he' : |d-BaseSine.slope (u:UnitAddCircle)| ≤ 2*Real.pi := by
      nlinarith only [hh,he,Real.pi_pos]
    have hS : |BaseSine.slope (u:UnitAddCircle)| ≤ 2*Real.pi := by
      simpa only [mul_one,add_zero,stripKickBound,abs_one,abs_zero] using angularKick_abs_le (u:UnitAddCircle) 1 0
    refine ⟨d,hd,?_⟩
    have h := abs_add_le (d-BaseSine.slope (u:UnitAddCircle)) (BaseSine.slope (u:UnitAddCircle))
    rw [sub_add_cancel] at h
    linarith only [h,hS,he']
  obtain ⟨hlc,hrc,hle,hre⟩ := extremeSeed_membership b hb
  by_cases hi : i.2=true
  · obtain ⟨d,hd,he⟩ := hD _ _ hlc hre
    refine ⟨d,?_,he⟩
    change HasDerivAt (secondOrientedLower b α a τ n i) d u
    have hEq : secondOrientedLower b α a τ n i = firstStripLowerDiff b α a id (fun _ => τ) n := by
      funext v
      simp only [secondOrientedLower,if_pos hi]
    rw [hEq]
    exact hd
  · obtain ⟨d,hd,he⟩ := hD _ _ hrc hle
    refine ⟨-d,?_,by simpa only [abs_neg] using he⟩
    change HasDerivAt (secondOrientedLower b α a τ n i) (-d) u
    have hEq : secondOrientedLower b α a τ n i = -(firstStripUpperDiff b α a id (fun _ => τ) n) := by
      funext v
      simp only [secondOrientedLower,if_neg hi,Pi.neg_apply]
    rw [hEq]
    exact hd.neg

def criticalBaseLowerWidth (b : ℝ) (n : ℕ) : ℝ :=
  (expandingHalfWidth b/(2*Real.pi))*((b⁻¹)^4)^n

set_option maxHeartbeats 750000 in
/-- Quantitative lower width of each actual critical component.
At its left root the opposite extreme differs by at least the
backward edge gap, and its variation to the right root is bounded
by the uniform phase derivative estimate. -/
theorem MovingTerminalHistory.critical_lift_lower_width {b α : ℝ} {hb₀ : 0 < b} {U : Set ℝ}
    {N : ℕ} [NeZero N] {level : ℝ→Fin N→Set UnitAddCircle} {size horizon : Fin N→ℕ}
    {previous parent current : ℝ→Set UnitAddCircle} {split n : ℕ}
    (D : MovingTerminalHistory b α hb₀ U level size horizon previous parent current split n)
    (hb : 24 ≤ b) (hn : 0 < n)
    (hratio : (∑ i, ((size i+2:ℕ):ℝ)/((horizon i+1:ℕ):ℝ))≤1/30)
    {τ : ℝ} (hτ : τ∈U) (i : InitialArcLabel) :
    criticalBaseLowerWidth b n≤D.motion.arcs.right i τ-D.motion.arcs.left i τ := by
  let a := scaleAnisotropy b hb₀
  let l := D.motion.arcs.left i τ
  let r := D.motion.arcs.right i τ
  let g := secondOrientedLower b α a τ n i
  have hlr : l<r := (D.motion.arcs.endpoints τ hτ i).1
  have hl : l∈Icc l r := left_mem_Icc.mpr hlr.le
  have hr : r∈Icc l r := right_mem_Icc.mpr hlr.le
  have hC (u : ℝ) (hu : u∈Icc l r) := D.motion.chart τ hτ i u ((closure_Ioo hlr.ne).symm ▸ hu)
  have hUpper (u : ℝ) (hu : u∈Ioo l r) :
      ∃ d, HasDerivAt g d u ∧ |d|≤4*Real.pi := by
    have hCur : (u:UnitAddCircle)∈current τ := by
      rw [D.motion.cover hτ]
      exact mem_iUnion.mpr ⟨i,u,hu,rfl⟩
    exact TerminalOverlapStage.oriented_lower_deriv_bound b α τ u hb hb₀ hn hratio i
      (D.current_subset hτ hCur) (D.stage τ hτ) (hC u (Ioo_subset_Icc_self hu))
  have hgC : Continuous g := by
    unfold g secondOrientedLower
    split
    · exact firstStripGraphDifference_continuous_at_fixed_twist α τ a _ _ n
    · exact (firstStripGraphDifference_continuous_at_fixed_twist α τ a _ _ n).neg
  have hIn : interior (Icc l r) ⊆ Ioo l r := by rw [interior_Icc]
  have hLip : g r-g l≤(4*Real.pi)*(r-l) :=
    (convex_Icc l r).image_sub_le_mul_sub_of_deriv_le hgC.continuousOn
      (fun u hu =>
        ((hUpper u (hIn hu)).choose_spec.1.differentiableAt).differentiableWithinAt)
      (fun u hu => by
        obtain ⟨d,hd,hB⟩ := hUpper u (hIn hu)
        rw [hd.deriv]
        exact (le_abs_self _).trans hB) l hl r hr hlr.le
  have hGap := strip_extreme_gap_lower b α τ hb₀ (by linarith) l n (hC l hl)
  dsimp only at hGap
  obtain ⟨hlRoot,hrRoot⟩ := D.motion.roots τ hτ i
  change secondOrientedUpper b α a τ n i l=0 at hlRoot
  change g r=0 at hrRoot
  have hrise : 2*expandingHalfWidth b*((b⁻¹)^4)^n≤g r-g l := by
    rw [hrRoot]
    by_cases hi : i.2=true
    · simp only [secondOrientedUpper,if_pos hi] at hlRoot
      change firstStripUpperDiff b α (scaleAnisotropy b hb₀) id (fun _ => τ) n l=0 at hlRoot
      simpa only [g,secondOrientedLower,if_pos hi,hlRoot] using hGap
    · simp only [secondOrientedUpper,if_neg hi,neg_eq_zero] at hlRoot
      change firstStripLowerDiff b α (scaleAnisotropy b hb₀) id (fun _ => τ) n l=0 at hlRoot
      simpa only [g,secondOrientedLower,if_neg hi,hlRoot,sub_zero,sub_neg_eq_add,zero_add] using hGap
  have hMul : (4*Real.pi)*criticalBaseLowerWidth b n ≤ (4*Real.pi)*(r-l) := by
    calc
      (4*Real.pi)*criticalBaseLowerWidth b n = 2*expandingHalfWidth b*((b⁻¹)^4)^n := by
        unfold criticalBaseLowerWidth
        field_simp
        <;> ring
      _ ≤ (4*Real.pi)*(r-l) := hrise.trans hLip
  exact le_of_not_gt fun h => (mul_lt_mul_of_pos_left h (show 0 < 4*Real.pi by positivity)).not_ge hMul

#print axioms backwardSeed_deriv_lower
#print axioms expandingHalfWidth_pos
#print axioms backwardStrip_edge_gap
#print axioms strip_extreme_gap_lower
#print axioms TerminalOverlapStage.oriented_lower_deriv_bound
#print axioms MovingTerminalHistory.critical_lift_lower_width

end
end AutonomousStrange.BaseProjective
