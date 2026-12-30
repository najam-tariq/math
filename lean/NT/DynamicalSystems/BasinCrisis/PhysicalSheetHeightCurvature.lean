import NT.DynamicalSystems.BasinCrisis.PhysicalChartJetBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace BasinCrisis

open Function Real Filter
open scoped Topology
noncomputable section

/-- The homogeneous horizontal second derivative of the actual
height update in physical sheet coordinates. -/
def physicalHorizontalHeightCurvature (F : PhysicalSheetInput→PhysicalSheetInput)
    (p : PhysicalSheetInput) : ℝ :=
  (sheetSecond F p (0,1) (0,1)).1.1.2

private def physicalHeightRead : PhysicalSheetInput →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ)).comp
      (ContinuousLinearMap.fst ℝ PhysicalSheetCenter ℝ))

/-- Differentiate twice on a horizontal slice of the actual physical
lift. This keeps angle, height and both parameters fixed. -/
theorem physicalHorizontalHeightCurvature_eq_deriv
    {F : PhysicalSheetInput→PhysicalSheetInput} (hF : ContDiff ℝ 2 F)
    (p : PhysicalSheetInput) :
    physicalHorizontalHeightCurvature F p =
      deriv (deriv (fun x => (F (p.1,x)).1.1.2)) p.2 := by
  let H := physicalHeightRead
  let X : PhysicalSheetInput := (0,1)
  let q := fun x : ℝ => (p.1,x)
  have hq (x : ℝ) : HasDerivAt q X x :=
    (hasDerivAt_const x p.1).prodMk (hasDerivAt_id x)
  have hf (x : ℝ) : HasDerivAt (fun y => (F (p.1,y)).1.1.2)
      (H (fderiv ℝ F (q x) X)) x :=
    H.hasFDerivAt.comp_hasDerivAt x
      ((((hF.differentiable (by norm_num)) (q x)).hasFDerivAt).comp_hasDerivAt x (hq x))
  have he : deriv (fun x => (F (p.1,x)).1.1.2) = fun x => H (fderiv ℝ F (q x) X) :=
    funext fun x => (hf x).deriv
  have hg : Differentiable ℝ (fderiv ℝ F) := (hF.fderiv_right (m:=1) (by norm_num)).differentiable_one
  let Q := H.comp (ContinuousLinearMap.apply ℝ PhysicalSheetInput X)
  have hh := Q.hasFDerivAt.comp_hasDerivAt p.2
    ((((hg (q p.2)).hasFDerivAt)).comp_hasDerivAt p.2 (hq p.2))
  change HasDerivAt (fun x => H (fderiv ℝ F (q x) X))
    (physicalHorizontalHeightCurvature F p) p.2 at hh
  rw [he,hh.deriv]

theorem physicalReference_horizontal_height_curvature (k : ℕ) (δ ε η : ℝ)
    (p : PhysicalSheetInput) :
    physicalHorizontalHeightCurvature (physicalSheetMap (physicalReferenceFamily k δ ε η)) p =
      ε*η*(2*Real.pi)^2*Real.cos ((2*Real.pi)*p.2) := by
  rw [physicalHorizontalHeightCurvature_eq_deriv
    (physicalSheetMap_contDiff (physicalReferenceFamily_contDiff k δ ε η 2))]
  let a := 2*Real.pi
  let c := p.1.1.2 - ε*radial p.1.1.2
  let μ := p.1.2.1
  let h (x : ℝ) := c+ε*(η*(1-Real.cos (a*x))-μ)
  change deriv (deriv h) p.2 = _
  have h₁ (x : ℝ) : HasDerivAt h (ε*η*a*Real.sin (a*x)) x := by
    have hx : HasDerivAt (fun y : ℝ => a*y) a x := by simpa using (hasDerivAt_id x).const_mul a
    have hv := (((((hasDerivAt_const x (1:ℝ)).sub hx.cos).const_mul η).sub_const μ).const_mul ε).const_add c
    exact hv.congr_deriv (by ring)
  have h₂ : HasDerivAt (fun y : ℝ => ε*η*a*Real.sin (a*y))
      (ε*η*a^2*Real.cos (a*p.2)) p.2 := by
    have hx : HasDerivAt (fun y : ℝ => a*y) a p.2 := by
      simpa using (hasDerivAt_id p.2).const_mul a
    exact (hx.sin.const_mul (ε*η*a)).congr_deriv (by ring)
  rw [show deriv h = fun y => ε*η*a*Real.sin (a*y) from funext fun y => (h₁ y).deriv,h₂.deriv]

/-- A uniform second derivative error in the full graph chart
controls the actual physical height curvature in a unit
horizontal direction. -/
theorem physicalHorizontalHeightCurvature_error
    {F G : PhysicalSheetInput→PhysicalSheetInput} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (p : PhysicalSheetInput) {e : ℝ}
    (h : ‖iteratedFDeriv ℝ 2 (F-G) p‖ ≤ e) :
    |physicalHorizontalHeightCurvature F p-physicalHorizontalHeightCurvature G p| ≤ e := by
  let u : PhysicalSheetInput := (0,1)
  have hu : ‖u‖=1 := by simp [u,Prod.norm_def]
  have hb := sheet_second_apply_bound (F-G) p u u
  rw [hu,mul_one,mul_one] at hb
  have he : ‖sheetSecond (F-G) p‖ ≤ e := by
    rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
    exact h
  have hh := (norm_snd_le (sheetSecond (F-G) p u u).1.1).trans
    ((norm_fst_le (sheetSecond (F-G) p u u).1).trans
      ((norm_fst_le (sheetSecond (F-G) p u u)).trans (hb.trans he)))
  rw [chart_second_sub hF hG] at hh
  change ‖(sheetSecond F p u u).1.1.2-(sheetSecond G p u u).1.1.2‖ ≤ e at hh
  simpa only [physicalHorizontalHeightCurvature,Real.norm_eq_abs,u] using hh

/-- The reference retains at least half its horizontal forcing
curvature on the fixed strip `|x| ≤ 1/6`. -/
theorem physicalReference_horizontal_height_curvature_lower (k : ℕ) (δ ε η : ℝ)
    (hεη : 0 ≤ ε*η) (p : PhysicalSheetInput) (hp : |p.2| ≤ 1/6) :
    (ε*η*(2*Real.pi)^2)/2 ≤
      physicalHorizontalHeightCurvature (physicalSheetMap (physicalReferenceFamily k δ ε η)) p := by
  rw [physicalReference_horizontal_height_curvature]
  have ha : |(2*Real.pi)*p.2| ≤ Real.pi/3 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    have h := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*Real.pi)
    linarith
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith [Real.pi_pos] : Real.pi/3 ≤ Real.pi) ha
  rw [Real.cos_abs,Real.cos_pi_div_three] at hcos
  have hc : 0 ≤ ε*η*(2*Real.pi)^2 := mul_nonneg hεη (sq_nonneg _)
  simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hcos hc

theorem physical_horizontal_height_curvature_lower_of_jet_error
    (k : ℕ) (δ ε η : ℝ) (hεη : 0 ≤ ε*η)
    {F : PhysicalSheetInput→PhysicalSheetInput} (hF : ContDiff ℝ 2 F)
    (p : PhysicalSheetInput) (hp : |p.2| ≤ 1/6) {e : ℝ}
    (he : ‖iteratedFDeriv ℝ 2 (F-physicalSheetMap (physicalReferenceFamily k δ ε η)) p‖ ≤ e) :
    (ε*η*(2*Real.pi)^2)/2-e ≤ physicalHorizontalHeightCurvature F p := by
  have h := physicalHorizontalHeightCurvature_error hF
    (physicalSheetMap_contDiff (physicalReferenceFamily_contDiff k δ ε η 2)) p he
  have hr := physicalReference_horizontal_height_curvature_lower k δ ε η hεη p hp
  linarith [(abs_le.mp h).1]

/-- The same lower bound applies to the original map on any open
neighborhood where it agrees with the smooth chart extension. -/
theorem physical_horizontal_height_curvature_lower_of_local_jet_error
    (k : ℕ) (δ ε η : ℝ) (hεη : 0 ≤ ε*η)
    {F T : PhysicalSheetInput→PhysicalSheetInput} (hT : ContDiff ℝ 2 T)
    (p : PhysicalSheetInput) (hg : T =ᶠ[𝓝 p] F) (hp : |p.2| ≤ 1/6) {e : ℝ}
    (he : ‖iteratedFDeriv ℝ 2 (F-physicalSheetMap (physicalReferenceFamily k δ ε η)) p‖ ≤ e) :
    (ε*η*(2*Real.pi)^2)/2-e ≤ physicalHorizontalHeightCurvature F p := by
  let ref := physicalSheetMap (physicalReferenceFamily k δ ε η)
  have hg' : (T-ref) =ᶠ[𝓝 p] (F-ref) := hg.sub EventuallyEq.rfl
  have he' : ‖iteratedFDeriv ℝ 2 (T-ref) p‖ ≤ e := by
    rw [(hg'.iteratedFDeriv ℝ 2).eq_of_nhds]
    exact he
  have hh := physical_horizontal_height_curvature_lower_of_jet_error k δ ε η hεη hT p hp he'
  unfold physicalHorizontalHeightCurvature sheetSecond at hh ⊢
  rw [hg.fderiv.fderiv_eq] at hh
  exact hh

/-- The original physical height has a quantitative horizontal
curvature lower bound on the inner slab in graph coordinates.
This does not yet subtract the moving barrier or change phase. -/
theorem physical_local_slab_height_curvature_lower (δ ε η : ℝ) (hεη : 0 ≤ ε*η)
    (b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)) :
    ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ (c : PhysicalSheetSlabCoordinates) (b : ContDiffBump c),
      b.rIn=b0.rIn → b.rOut=b0.rOut →
      ∀ (k : ℕ) (R σ w τ : ℝ) (L : PhysicalSheetInput→LiftState),
      b.rOut < R → 0 ≤ σ → 0 ≤ w → w ≤ 1 →
      ContDiffOn ℝ 4 L (physicalLocalCylinder c R) →
      (∀ p ∈ physicalLocalCylinder c R, ∀ j : ℕ, j ≤ 4 →
        ‖iteratedFDeriv ℝ j (L-physicalReferenceFamily k δ ε η) p‖ ≤ σ) →
      ∀ S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ,
      let D := max B (4*(k:ℝ)+1)
      let e := 16*A*σ
      ∀ p ∈ physicalLocalCylinder c b.rIn, |p.2| ≤ 1/6 →
        (ε*η*(2*Real.pi)^2)/2-(5*D*w+8*e+2*w*(8*(D+e))^2) ≤
          physicalHorizontalHeightCurvature (sheetCoordinateMap (physicalSheetMap L) S.graph) p := by
  obtain ⟨A,B,hA,hB,hJet⟩ := physical_local_slab_chart_jet_error δ ε η b0
  obtain ⟨_,_,hExt⟩ := physicalSlabLocalLift_jet_bounds_uniform b0
  refine ⟨A,B,hA,hB,fun c b hi ho k R σ w τ L hR hσ hw hw₁ hL hLoc S p hp hx => ?_⟩
  obtain ⟨hF,_,_⟩ := hExt c b hi ho k δ ε η R σ L hR hσ hL hLoc
  have hF₂ : ContDiff ℝ 2 (physicalSlabLocalLift k δ ε η b L) := hF.of_le (by norm_num)
  have hT := sheetCoordinateMap_contDiff (physicalSheetMap_contDiff hF₂) (S.smooth.of_le (by norm_num))
  have hp' : sheetGraphCoords S.graph p ∈ physicalLocalCylinder c b.rIn := hp
  have hg := physicalSlab_chart_germ b k δ ε η L S.graph S.smooth.continuous hp'
  rw [show sheetZeroCoords S.graph (sheetGraphCoords S.graph p)=p from
    (sheetZeroHomeomorph S.graph S.smooth.continuous).right_inv p] at hg
  exact physical_horizontal_height_curvature_lower_of_local_jet_error k δ ε η hεη hT p hg hx
    (hJet c b hi ho k R σ w τ L hR hσ hw hw₁ hL hLoc S p hp 2 (by decide))

#print axioms physicalReference_horizontal_height_curvature
#print axioms physicalHorizontalHeightCurvature_error
#print axioms physical_horizontal_height_curvature_lower_of_local_jet_error
#print axioms physical_local_slab_height_curvature_lower

end
end BasinCrisis
