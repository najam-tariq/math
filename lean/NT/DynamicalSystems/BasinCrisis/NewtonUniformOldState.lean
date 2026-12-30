import NT.DynamicalSystems.BasinCrisis.NewtonMovingNormalNeighborhood

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Uniform input bounds measured at the actual sampled path, before
the normal frame or a retained row has been constructed. -/
structure NewtonLiteralFrameNeighborhood {R s : ℝ} (I : NewtonAdmissiblePath R) (h : s < R)
    (α L δ ε ρ : ℝ) : Prop where
  radius_nonneg : 0 ≤ ρ
  radius_small : ρ ≤ 1/16
  tangent : ∀ z : fourierStrip s,
    ‖newtonVectorEval (newtonSampledColumns I h α).tangent z-newtonTangentUnit‖ ≤ ρ
  jet : ∀ z : fourierStrip s,
    ‖I.ambient.first (newtonLiftPath I.k I.μ I.ν z)-complexReferenceAxisJet L δ ε z 0‖ ≤ ρ
  shear : ∀ z : fourierStrip s, ‖complexReferenceShear δ z‖ ≤ ρ

namespace NewtonLiteralFrameNeighborhood

variable {R s α L δ ε ρ : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

theorem tangentLower (A : NewtonLiteralFrameNeighborhood I h α L δ ε ρ) (z : fourierStrip s) :
    (1/2:ℝ) ≤ ‖(newtonSampledColumns I h α).tangent.1.val z‖ :=
  newtonMovingTangent_lower A.radius_small (A.tangent z)

private theorem fastUnit_norm : ‖ambientFastDirection‖ = 1 := by
  norm_num [ambientFastDirection,newtonFastUnit,Prod.norm_def]

private theorem slowUnit_norm : ‖ambientSlowDirection‖ = 1 := by
  norm_num [ambientSlowDirection,newtonSlowUnit,Prod.norm_def]

theorem normal_entries (A : NewtonLiteralFrameNeighborhood I h α L δ ε ρ)
    (ht : ∀ z, (1/2:ℝ) ≤ ‖(newtonSampledColumns I h α).tangent.1.val z‖) (z : fourierStrip s) :
    let N := stripNormalAt ((newtonSampledColumns I h α).normal ht).stripValues z
    ‖N.lam-(L:ℂ)‖ ≤ ρ+4*ρ^2 ∧ ‖N.b‖ ≤ ρ+2*ρ^2 ∧
      ‖N.c‖ ≤ ρ+4*ρ^2 ∧ ‖N.a-1‖ ≤ ρ+2*ρ^2 := by
  let J (w : fourierStrip s) := I.ambient.first (newtonLiftPath I.k I.μ I.ν w)
  let V (w : fourierStrip s) := complexReferenceAxisJet L δ ε w 0
  have hcol (w : fourierStrip s) (v : NewtonParameterizedState) (hv : ‖v‖=1) :
      ‖J w v-V w v‖ ≤ ρ := by
    have hb := (J w-V w).le_opNorm v
    rw [hv,mul_one] at hb
    exact hb.trans (A.jet w)
  apply (newtonSampledColumns I h α).movingNormal_entry_bounds ht A.tangent A.shear _ _ z
  · intro w
    change ‖newtonVectorEval (I.sampleFirst h.le ambientFastDirection) w -
      (complexReferenceShear δ w,(L:ℂ),0)‖ ≤ ρ
    rw [I.sampleFirst_eval]
    have hb := hcol w ambientFastDirection fastUnit_norm
    dsimp only [J,V] at hb
    rwa [complexReferenceAxisJet_fast] at hb
  · intro w
    change ‖newtonVectorEval (I.sampleFirst h.le ambientSlowDirection) w-(0,0,1)‖ ≤ ρ
    rw [I.sampleFirst_eval]
    have hb := hcol w ambientSlowDirection slowUnit_norm
    dsimp only [J,V] at hb
    rwa [complexReferenceAxisJet_slow,complexReferenceRadialDerivative_zero,mul_zero,sub_zero] at hb

theorem normal_near (A : NewtonLiteralFrameNeighborhood I h α L δ ε ρ)
    (ht : ∀ z, (1/2:ℝ) ≤ ‖(newtonSampledColumns I h α).tangent.1.val z‖) :
    NearStripNormal s ((newtonSampledColumns I h α).normal ht).stripValues L := by
  have hp := mul_le_mul_of_nonneg_right A.radius_small A.radius_nonneg
  have h4 : ρ+4*ρ^2 ≤ 1/8 := by nlinarith [A.radius_small]
  have h2 : ρ+2*ρ^2 ≤ 1/8 := by nlinarith [A.radius_small]
  intro z
  obtain ⟨hLam,hb,hc,ha⟩ := A.normal_entries ht z
  exact ⟨hLam.trans h4,hb.trans h2,hc.trans h4,ha.trans h2⟩

end NewtonLiteralFrameNeighborhood

namespace NewtonOldState

variable {R s α L δ ε ρ : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

/-- Construct the actual old state from ambient jet and tangent bounds.
The reciprocal and the slow graph require no additional input data. -/
def ofLiteralNeighborhood (A : NewtonLiteralFrameNeighborhood I h α L δ ε ρ)
    (hL : 3 ≤ L) (u : NewtonAnalytic s) (E : ℝ)
    (hdef : ∀ z ∈ fourierStrip R, ‖newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z‖ ≤ E) :
    NewtonOldState I h α :=
  ⟨u,E,hdef,A.tangentLower,L,hL,A.normal_near A.tangentLower⟩

theorem literal_slope_small (X : NewtonOldState I h α)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) :
    ‖X.slowFrame.P.val‖ ≤ ρ := by
  have hb : ‖X.slowFrame.N.b.val‖ ≤ ρ+2*ρ^2 := by
    apply (BoundedContinuousFunction.norm_le (by nlinarith [A.radius_nonneg])).2
    intro z
    exact (A.normal_entries X.tangentLower z).2.1
  have hg := slow_graph_norm_le_offdiagonal X.slowFrame.large X.slowFrame.near
    X.slowFrame.small X.slowFrame.graph
  have hp := mul_le_mul_of_nonneg_right A.radius_small A.radius_nonneg
  change ‖X.slowFrame.P.val‖ ≤ (4/5)*‖X.slowFrame.N.b.val‖ at hg
  have hsq : ρ^2 ≤ ρ/16 := by nlinarith
  exact hg.trans ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans
    (by nlinarith [A.radius_nonneg]))

theorem literal_frame_near (X : NewtonOldState I h α)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hlog : ‖X.scaleLog.val‖ ≤ ρ) :
    NearNewtonFrameSamples X.samples ε ρ := by
  have hP := X.literal_slope_small A
  apply sampled_near_literal_reference X.samples (fun z => I.ambient.first (newtonLiftPath I.k I.μ I.ν z))
    A.jet A.shear (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) A.tangent
  · intro z
    exact (X.slowFrame.P.val.norm_coe_le_norm z).trans hP
  · intro z
    exact (X.slowFrame.P.val.norm_coe_le_norm (stripTranslation s α z)).trans hP
  · intro z
    exact (X.scaleLog.val.norm_coe_le_norm z).trans hlog
  · intro z
    exact (X.scaleLog.val.norm_coe_le_norm (stripTranslation s α z)).trans hlog

theorem literal_firstTwo_pivotInputs (X : NewtonOldState I h α)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (hε : 0 ≤ ε)
    (hlog : ‖X.scaleLog.val‖ ≤ ρ) :
    NearFirstTwoPivots X.coefficients ε ((6+4*ε)*ρ) :=
  nearFirstTwoPivots_of_frame_samples hε A.radius_nonneg (A.radius_small.trans (by norm_num))
    X.coefficients X.samples X.reads.coeff (X.literal_frame_near A hlog)

theorem literal_fastDiagonal_close (X : NewtonOldState I h α)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (z : fourierStrip s) :
    ‖X.input.fastDiagonal.val z-(X.L:ℂ)‖ ≤ 2*ρ := by
  have hP := X.literal_slope_small A
  let N := stripNormalAt X.slowFrame.N.stripValues z
  let p := X.slowFrame.P.val (stripTranslation s α z)
  have hp : ‖p‖ ≤ ρ := (X.slowFrame.P.val.norm_coe_le_norm _).trans hP
  have he := A.normal_entries X.tangentLower z
  have hl : ‖N.lam-(X.L:ℂ)‖ ≤ ρ+4*ρ^2 := he.1
  have hc : ‖N.c‖ ≤ ρ+4*ρ^2 := he.2.2.1
  change ‖(N.lam-p*N.c)-(X.L:ℂ)‖ ≤ 2*ρ
  rw [show N.lam-p*N.c-(X.L:ℂ) = (N.lam-(X.L:ℂ))-p*N.c by ring]
  have hρ := mul_le_mul_of_nonneg_right A.radius_small A.radius_nonneg
  have h4 : ρ+4*ρ^2 ≤ (5/4)*ρ := by nlinarith
  have hProd : ‖p*N.c‖ ≤ (1/16)*((5/4)*ρ) := by
    rw [norm_mul]
    exact mul_le_mul (hp.trans A.radius_small) (hc.trans h4) (norm_nonneg _) (by norm_num)
  exact (norm_sub_le _ _).trans ((add_le_add (hl.trans h4) hProd).trans (by linarith [A.radius_nonneg]))

theorem literal_fastDiagonal_lower (X : NewtonOldState I h α)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ) (z : fourierStrip s) :
    (5/2:ℝ) ≤ ‖X.input.fastDiagonal.val z‖ := by
  have hd := X.literal_fastDiagonal_close A z
  have h := norm_sub_norm_le (X.L:ℂ) (X.input.fastDiagonal.val z)
  rw [norm_sub_rev,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [X.large])] at h
  linarith [X.large,A.radius_small]

#print axioms NewtonLiteralFrameNeighborhood.normal_entries
#print axioms NewtonLiteralFrameNeighborhood.normal_near
#print axioms literal_slope_small
#print axioms literal_firstTwo_pivotInputs
#print axioms literal_fastDiagonal_lower

end NewtonOldState
end
end CoupledNewtonData
end BasinCrisis
