import NT.DynamicalSystems.BasinCrisis.NewtonRealizedAngleRecurrence
import NT.DynamicalSystems.BasinCrisis.NewtonRawAngleVariation

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The centered metric on the actual mesh observations controls the
two physical paths on the active strip. Only the bare angular
coordinate adds the explicit difference of rotation angles. -/
theorem literal_centered_pair_path_inputs
    {A : NewtonDeckAmbient} {s w α β L e₁ e₂ D : ℝ} {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L e₁ hw i) (Y : NewtonLiteralStage A s w β L e₂ hw i)
    (h : literalCenteredPairSize X Y ≤ D) :
    let l := (newtonMeasuredActive_lt s hw i).le
    newtonVectorSup (newtonAnalyticVectorRestrict l X.path.k-newtonAnalyticVectorRestrict l Y.path.k) ≤ D ∧
    ‖(X.old.scaleLog-Y.old.scaleLog).val‖ ≤ D ∧
    ‖X.path.μ-Y.path.μ‖ ≤ D ∧
    ‖X.path.ν-Y.path.ν‖ ≤ D+|α-β| ∧
    ∀ z : fourierStrip (newtonFiveWork s w i 0),
      ‖newtonLiftPath X.path.k X.path.μ X.path.ν z-newtonLiftPath Y.path.k Y.path.μ Y.path.ν z‖ ≤ D+|α-β| := by
  let l := (newtonMeasuredActive_lt s hw i).le
  obtain ⟨hk,_,hh,hμ,hν⟩ := newtonActive_dist_components h
  have hD := dist_nonneg.trans h
  change ‖newtonVectorBounded (newtonAnalyticVectorRestrict l X.path.k)-
    newtonVectorBounded (newtonAnalyticVectorRestrict l Y.path.k)‖ ≤ D at hk
  change ‖(X.old.scaleLog-Y.old.scaleLog).val‖ ≤ D at hh
  change ‖X.path.μ-Y.path.μ‖ ≤ D at hμ
  change ‖(X.path.ν-(α:ℂ))-(Y.path.ν-(β:ℂ))‖ ≤ D at hν
  have hν' : ‖X.path.ν-Y.path.ν‖ ≤ D+|α-β| := by
    rw [show X.path.ν-Y.path.ν=
      ((X.path.ν-(α:ℂ))-(Y.path.ν-(β:ℂ)))+((α:ℂ)-(β:ℂ)) by ring]
    exact (norm_add_le _ _).trans (add_le_add hν (by rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]))
  have hPt (z : fourierStrip (newtonFiveWork s w i 0)) :
      ‖newtonVectorEval (newtonAnalyticVectorRestrict l X.path.k-newtonAnalyticVectorRestrict l Y.path.k) z‖ ≤ D :=
    ((newtonVectorBounded (newtonAnalyticVectorRestrict l X.path.k)-
      newtonVectorBounded (newtonAnalyticVectorRestrict l Y.path.k)).norm_coe_le_norm z).trans hk
  refine ⟨newtonVectorSup_le_of_eval hD _ hPt,hh,hμ,hν',?_⟩
  intro z
  have hz : (z:ℂ) ∈ fourierStrip (newtonMeasuredOuter s w i) := lt_of_lt_of_le z.property l
  simp only [newtonLiftPath,newtonLiftEmbedding,stripExtend_apply _ hz,Prod.mk_sub_mk,add_sub_add_left_eq_sub]
  have hB : D ≤ D+|α-β| := le_add_of_nonneg_right (abs_nonneg _)
  exact max_le ((hPt z).trans hB) (max_le (hμ.trans hB) hν')

#print axioms literal_centered_pair_path_inputs

end
end CoupledNewtonData
end BasinCrisis
