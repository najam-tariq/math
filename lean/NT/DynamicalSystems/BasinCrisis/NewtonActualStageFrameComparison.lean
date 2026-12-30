import NT.DynamicalSystems.BasinCrisis.NewtonSmallScaleReadComparison
import NT.DynamicalSystems.BasinCrisis.NewtonSampledNormalRotation

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

theorem newtonVectorSup_restrict_le {R s : ℝ} (h : s ≤ R) (v : NewtonAnalyticVector R) :
    newtonVectorSup (newtonAnalyticVectorRestrict h v) ≤ newtonVectorSup v :=
  max_le_max (newtonRestrict_val_norm_le h _) (max_le_max
    (newtonRestrict_val_norm_le h _) (newtonRestrict_val_norm_le h _))

theorem newtonAnalyticVectorRestrict_sub {R s : ℝ} (h : s ≤ R) (v w : NewtonAnalyticVector R) :
    newtonAnalyticVectorRestrict h (v-w) =
      newtonAnalyticVectorRestrict h v-newtonAnalyticVectorRestrict h w := by
  rcases v with ⟨a,b,c⟩
  rcases w with ⟨x,y,z⟩
  simp only [newtonAnalyticVectorRestrict,Prod.mk_sub_mk,map_sub]

theorem NewtonRawColumnBounds.restrict {R s K : ℝ} {X : NewtonSampledColumns R}
    (hX : NewtonRawColumnBounds X K) (h : s ≤ R) : NewtonRawColumnBounds (X.restrict h) K :=
  ⟨(newtonVectorSup_restrict_le h _).trans hX.fast,(newtonVectorSup_restrict_le h _).trans hX.slow,
    (newtonVectorSup_restrict_le h _).trans hX.height,(newtonVectorSup_restrict_le h _).trans hX.angle⟩

theorem newtonRawColumnsDifference_restrict {R s : ℝ} (X Y : NewtonSampledColumns R) (h : s ≤ R) :
    (newtonRawColumnsDifference X Y).restrict h =
      newtonRawColumnsDifference (X.restrict h) (Y.restrict h) := by
  simp only [NewtonSampledColumns.restrict,newtonRawColumnsDifference,newtonAnalyticVectorRestrict_sub]

private theorem norm_raw_reciprocal_bound {R s t α : ℝ}
    {I : NewtonAdmissiblePath R} {h : s < R}
    (X : NewtonOldState I h α) (ht : t ≤ s) :
    ‖((X.input.restrict ht).k).val‖ ≤ 2 :=
  (newtonRestrict_val_norm_le ht _).trans
    ((newtonAnalyticReciprocal_bound X.raw.tangent.1 (by norm_num) X.tangentLower).trans_eq (by norm_num))

private theorem norm_raw_reciprocal_difference {R S s t α β D : ℝ}
    {I : NewtonAdmissiblePath R} {J : NewtonAdmissiblePath S}
    {hI : s < R} {hJ : s < S}
    (X : NewtonOldState I hI α) (Y : NewtonOldState J hJ β) (ht : t ≤ s)
    (hd : ‖((X.raw.restrict ht).tangent.1-(Y.raw.restrict ht).tangent.1).val‖ ≤ D) :
    ‖((X.input.restrict ht).k-(Y.input.restrict ht).k).val‖ ≤ 4*D := by
  let f := (X.raw.restrict ht).tangent.1.val
  let g := (Y.raw.restrict ht).tangent.1.val
  have hf : ∀ z, (1/2:ℝ) ≤ ‖f z‖ := fun z => X.tangentLower (stripInclusion ht z)
  have hg : ∀ z, (1/2:ℝ) ≤ ‖g z‖ := fun z => Y.tangentLower (stripInclusion ht z)
  exact (stripReciprocal_diff_le_four f g hf hg).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num))

def newtonRawPairWidthCost (K D α β a t : ℝ) : ℝ :=
  (1+K+K/((a-t)/2))*(D+|α-β|)

def newtonFramePairWidthCost (K D α β a t u : ℝ) : ℝ :=
  let R := newtonRawPairWidthCost K D α β a t
  let S := (1+2*K)^2*R+(1/4)/((t-u)/2)*|α-β|
  4*(5*R+2*S+D+(1/16)/((a-u)/2)*|α-β|)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 3500 in
/-- Bounds on the retained read and all raw ambient columns for two
actual stages. The first loss compares their shifted tangents and
normal blocks. The second controls the actual slow graph and its
shift; the two exponential scales use the old log radius. -/
theorem literal_stage_frame_comparison
    {A : NewtonDeckAmbient} {s w α β L e₁ e₂ D t u r K : ℝ} {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L e₁ hw i) (Y : NewtonLiteralStage A s w β L e₂ hw i)
    (ht : t < newtonFiveWork s w i 0) (hu : u < t)
    (hPair : literalCenteredPairSize X Y ≤ D)
    (hK : 2 ≤ K)
    (hTX : newtonVectorSup (newtonLiftTangent (newtonMeasuredActive_lt s hw i) X.path.k) ≤ K)
    (hTY : newtonVectorSup (newtonLiftTangent (newtonMeasuredActive_lt s hw i) Y.path.k) ≤ K)
    (hLX : ‖X.old.scaleLog.val‖ ≤ 1/16) (hLY : ‖Y.old.scaleLog.val‖ ≤ 1/16)
    (c : fourierStrip t → NewtonParameterizedState)
    (hBall : ∀ z, closedBall (c z) r ⊆ A.tube)
    (hSecond : ∀ z x, x ∈ closedBall (c z) r → ‖A.second x‖ ≤ K)
    (hFirst : ∀ z : fourierStrip t, ‖A.first (newtonLiftPath Y.path.k Y.path.μ Y.path.ν z)‖ ≤ K)
    (hX : ∀ z, newtonLiftPath X.path.k X.path.μ X.path.ν z ∈ closedBall (c z) r)
    (hY : ∀ z, newtonLiftPath Y.path.k Y.path.μ Y.path.ν z ∈ closedBall (c z) r) :
    let h := (hu.trans ht).le
    let R := newtonRawPairWidthCost K D α β (newtonFiveWork s w i 0) t
    let C := newtonFramePairWidthCost K D α β (newtonFiveWork s w i 0) t u
    NewtonReadFrameComparison (X.old.input.restrict h) (Y.old.input.restrict h) K C ∧
      NewtonRawColumnBounds (Y.old.raw.restrict h) K ∧
      NewtonRawColumnBounds (newtonRawColumnsDifference (X.old.raw.restrict h) (Y.old.raw.restrict h)) R := by
  let a := newtonFiveWork s w i 0
  let l := (hu.trans ht).le
  let rM := newtonRestrict ht.le
  let rU := newtonRestrict l
  let q := newtonMeasuredActive_lt s hw i
  let b := D+|α-β|
  let R := newtonRawPairWidthCost K D α β a t
  let N := (1+2*K)^2*R
  let V := N+(1/4)/((t-u)/2)*|α-β|
  let C := 5*R+2*V+D+(1/16)/((a-u)/2)*|α-β|
  have hK₀ : 0 ≤ K := by linarith
  have hD : 0 ≤ D := dist_nonneg.trans hPair
  have hb : 0 ≤ b := by unfold b; positivity
  have ht₁ := half_pos (sub_pos.mpr ht)
  have hu₁ := half_pos (sub_pos.mpr hu)
  have hl₁ := half_pos (sub_pos.mpr (hu.trans ht))
  have hR : 0 ≤ R := by unfold R newtonRawPairWidthCost; change 0 ≤ (1+K+K/((a-t)/2))*b; positivity
  have hv₀ : 0 ≤ V := by unfold V N; positivity
  have hLogShift : 0 ≤ (1/16:ℝ)/((a-u)/2)*|α-β| := by positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hKR : K*b ≤ R := by
    unfold R newtonRawPairWidthCost
    change K*b ≤ (1+K+K/((a-t)/2))*b
    exact mul_le_mul_of_nonneg_right (by linarith [div_nonneg hK₀ ht₁.le]) hb
  have hShiftR : D+(K/((a-t)/2))*|α-β| ≤ R := by
    unfold R newtonRawPairWidthCost
    change D+(K/((a-t)/2))*|α-β| ≤ (1+K+K/((a-t)/2))*(D+|α-β|)
    have hq := div_nonneg hK₀ ht₁.le
    nlinarith [mul_nonneg hD hK₀,mul_nonneg hD hq,mul_nonneg hK₀ (abs_nonneg (α-β))]
  obtain ⟨hRawOld,hRawDiff⟩ := literal_stage_raw_columns_from_common_balls X Y ht.le hPair c hK₀
    hBall hSecond hFirst hX hY
  have hRawDiff' : NewtonRawColumnBounds
      (newtonRawColumnsDifference (X.old.raw.restrict ht.le) (Y.old.raw.restrict ht.le)) R :=
    ⟨hRawDiff.fast.trans hKR,hRawDiff.slow.trans hKR,hRawDiff.height.trans hKR,hRawDiff.angle.trans hKR⟩
  have hTRx : newtonVectorSup (X.old.raw.restrict ht.le).tangent ≤ K := by
    apply (newtonVectorSup_restrict_le _ _).trans
    obtain ⟨h₁,h₂,h₃⟩ := newtonVectorSup_coordinates hTX
    exact max_le ((stripShift_norm_le α _).trans h₁)
      (max_le ((stripShift_norm_le α _).trans h₂) ((stripShift_norm_le α _).trans h₃))
  have hTRy : newtonVectorSup (Y.old.raw.restrict ht.le).tangent ≤ K := by
    apply (newtonVectorSup_restrict_le _ _).trans
    obtain ⟨h₁,h₂,h₃⟩ := newtonVectorSup_coordinates hTY
    exact max_le ((stripShift_norm_le β _).trans h₁)
      (max_le ((stripShift_norm_le β _).trans h₂) ((stripShift_norm_le β _).trans h₃))
  have hTR : newtonVectorSup ((X.old.raw.restrict ht.le).tangent-(Y.old.raw.restrict ht.le).tangent) ≤ R :=
    (newton_restricted_vector_shift_pair ht (newtonLiftTangent q X.path.k) (newtonLiftTangent q Y.path.k)
      (literal_centered_pair_tangent X Y hPair) hTY).trans hShiftR
  let F := X.old.slowFrame.restrict ht.le
  let G := Y.old.slowFrame.restrict ht.le
  have hΔ : NewtonNormalDifferenceBound F.N G.N N := by
    change NewtonNormalDifferenceBound (newtonNormalRestrict ht.le (X.old.raw.normal X.old.tangentLower))
      (newtonNormalRestrict ht.le (Y.old.raw.normal Y.old.tangentLower)) _
    rw [← NewtonSampledColumns.normal_restrict X.old.raw ht.le X.old.tangentLower,
      ← NewtonSampledColumns.normal_restrict Y.old.raw ht.le Y.old.tangentLower]
    exact sampled_normal_rotation_variation _ _ _ _ hTRx hRawOld.fast hRawOld.slow
      hTR hRawDiff'.fast hRawDiff'.slow
  have hL : G.L = F.L := Y.degree.trans X.degree.symm
  have hGraph := slow_log_inputs_rotation hu F G hL hΔ
  have hGraphCost :
      N+‖G.P.val‖/((t-u)/2)*|α-β| ≤ V :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right G.small hu₁.le)
      (abs_nonneg _))
  let B := X.old.input.restrict l
  let B' := Y.old.input.restrict l
  have hTilt : ‖(B.tilt-B'.tilt).val‖ ≤ 2*V :=
    hGraph.slope.trans (mul_le_mul_of_nonneg_left hGraphCost (by norm_num))
  have hTilt' : ‖(B.tiltShift-B'.tiltShift).val‖ ≤ 2*V :=
    hGraph.shifted.trans (mul_le_mul_of_nonneg_left hGraphCost (by norm_num))
  have hTX' : newtonVectorSup B.raw.tangent ≤ K :=
    (newtonVectorSup_restrict_le hu.le (X.old.raw.restrict ht.le).tangent).trans hTRx
  have hTY' : newtonVectorSup B'.raw.tangent ≤ K :=
    (newtonVectorSup_restrict_le hu.le (Y.old.raw.restrict ht.le).tangent).trans hTRy
  have hTR' : newtonVectorSup (B.raw.tangent-B'.raw.tangent) ≤ R := by
    change newtonVectorSup (newtonAnalyticVectorRestrict hu.le (X.old.raw.restrict ht.le).tangent-
      newtonAnalyticVectorRestrict hu.le (Y.old.raw.restrict ht.le).tangent) ≤ _
    rw [← newtonAnalyticVectorRestrict_sub]
    exact (newtonVectorSup_restrict_le _ _).trans hTR
  have hdk := norm_raw_reciprocal_difference X.old Y.old l (newtonVectorSup_coordinates hTR').1
  have hlog := (literal_centered_pair_path_inputs X Y hPair).2.1
  have hLog0 : ‖(B.logScale-B'.logScale).val‖ ≤ D := by
    change ‖(rU X.old.scaleLog-rU Y.old.scaleLog).val‖ ≤ _
    rw [← map_sub rU]
    exact (newtonRestrict_val_norm_le _ _).trans hlog
  have hLog1 : ‖(B.logShift-B'.logShift).val‖ ≤ D+(1/16:ℝ)/((a-u)/2)*|α-β| :=
    (newton_restricted_shift_pair (α:=α) (β:=β) (hu.trans ht) _ _).trans
      (add_le_add hlog (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLY hl₁.le) (abs_nonneg _)))
  have hFrame := read_frame_comparison_of_small_logs B B' hK hC
    ((norm_raw_reciprocal_bound X.old l).trans hK) ((norm_raw_reciprocal_bound Y.old l).trans hK)
    (hdk.trans (by unfold C; linarith)) hTX' hTY' (hTR'.trans (by unfold C; linarith))
    ((newtonRestrict_val_norm_le _ _).trans X.old.slowFrame.small)
    ((newtonRestrict_val_norm_le _ _).trans Y.old.slowFrame.small)
    (hTilt.trans (by unfold C; linarith)) (hTilt'.trans (by unfold C; linarith))
    ((newtonRestrict_val_norm_le _ _).trans hLX) ((newtonRestrict_val_norm_le _ _).trans hLY)
    (hLog0.trans (by unfold C; linarith)) (hLog1.trans (by unfold C; linarith))
  refine ⟨hFrame,hRawOld.restrict hu.le,?_⟩
  have hc := hRawDiff'.restrict hu.le
  rw [newtonRawColumnsDifference_restrict] at hc
  exact hc

#print axioms literal_stage_frame_comparison

end
end CoupledNewtonData
end BasinCrisis
