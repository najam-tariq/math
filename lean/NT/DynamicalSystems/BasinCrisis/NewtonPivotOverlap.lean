import NT.DynamicalSystems.BasinCrisis.CoupledNewtonFixedTangentPivot
import NT.DynamicalSystems.BasinCrisis.NewtonAmbientLogRestriction

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option maxHeartbeats 950000 in
/-- The tangent pivot bound also applies when the active solve is
wider than the fixed comparison strip. The active response is first
read on the common smaller strip; only the mean is transported back. -/
theorem tangent_pivot_from_overlap {R W S α γ τ ε δ : ℝ}
    (hS : 0 < S) (hW : 0 < W) (hSR : S ≤ R) (hWR : W < R) (hgap : R-W ≤ 1)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) {p : ℕ} (hp : τ ≤ p)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδ₂ : 4*δ ≤ ε)
    (B : CoupledNewtonData (NewtonAnalytic R)) (hB : NearFirstTwoPivots B ε δ)
    (Λ x0 xm xv : NewtonAnalytic R) (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖)
    (hxm : newtonFast α Λ xm = -B.fm) (hxv : newtonFast α Λ xv = -B.fv)
    (hSmall : fixedTangentPivotCost ε (newtonGapCost R W p γ)*δ ≤ 1/2)
    (yv : NewtonAnalytic S) :
    let UR := B.reduceSlow (newtonMean (hW.trans hWR)) x0 xm xv
    newtonMean hS yv = 0 →
    newtonCohomology S α yv = newtonRestrict hSR UR.slowv →
    (1/2:ℝ) ≤ ‖newtonMean hS ((B.map (newtonRestrict hSR)).tangentColumn
      (mapSlow (newtonRestrict hSR) UR) yv)‖ := by
  let U := min S W
  let hU : 0 < U := lt_min hS hW
  let hUS : U ≤ S := min_le_left _ _
  let hUW : U ≤ W := min_le_right _ _
  let φ := newtonRestrict hUS
  dsimp only
  intro hm he
  let UR := B.reduceSlow (newtonMean (hW.trans hWR)) x0 xm xv
  have hm' : newtonMean hU (φ yv)=0 := by
    rw [newtonRestrict_mean]
    exact hm
  have he' : newtonCohomology U α (φ yv) = newtonRestrict (hUW.trans hWR.le) UR.slowv := by
    rw [← newtonRestrict_cohomology]
    change φ (newtonCohomology S α yv) = _
    rw [he]
    rfl
  have hb := fixed_interior_tangent_pivot hU hUW hWR hgap hγ hα hp hε hδ hδ₁ hδ₂
    B hB Λ x0 xm xv hΛ hxm hxv hSmall (φ yv) hm' he'
  let BS := B.map (newtonRestrict hSR)
  let KS := mapSlow (newtonRestrict hSR) UR
  have hc : (B.map (newtonRestrict (hUW.trans hWR.le))).tangentColumn
      (mapSlow (newtonRestrict (hUW.trans hWR.le)) UR) (φ yv) =
        φ (BS.tangentColumn KS yv) := by
    simp only [tangentColumn, map_add, map_mul, map_smul]
    rfl
  change (1/2:ℝ) ≤ ‖newtonMean hU
    ((B.map (newtonRestrict (hUW.trans hWR.le))).tangentColumn
      (mapSlow (newtonRestrict (hUW.trans hWR.le)) UR) (φ yv))‖ at hb
  rw [hc,newtonRestrict_mean] at hb
  exact hb

/-- Fixed and active log means agree as soon as their directions
agree after restriction to a common direction strip. Their response
strips may lie on either side of each other. -/
theorem ambient_log_mean_on_overlap {R H α r₁ r₂ s₁ s₂ u v : ℝ}
    (I : NewtonAmbientLogInputs R H α)
    (hr₁ : r₁ ≤ R) (hr₂ : r₂ ≤ R) (hs₁ : s₁ ≤ H) (hs₂ : s₂ ≤ H)
    (h₁ : s₁ < r₁) (h₂ : s₂ < r₂)
    (hu₁ : u ≤ r₁) (hu₂ : u ≤ r₂) (hv₁ : v ≤ s₁) (hv₂ : v ≤ s₂)
    (hv : 0 < v) (hvu : v < u)
    (p₁ : NewtonDirections (NewtonAnalytic r₁)) (p₂ : NewtonDirections (NewtonAnalytic r₂))
    (he : newtonDirectionRestrict hu₁ p₁ = newtonDirectionRestrict hu₂ p₂) :
    newtonMean (hv.trans_le hv₁) ((I.restrict hr₁ hs₁).response h₁ p₁) =
      newtonMean (hv.trans_le hv₂) ((I.restrict hr₂ hs₂).response h₂ p₂) := by
  have h₁' := (I.restrict hr₁ hs₁).response_restrict hu₁ hv₁ h₁ hvu p₁
  have h₂' := (I.restrict hr₂ hs₂).response_restrict hu₂ hv₂ h₂ hvu p₂
  have ht : ((I.restrict hr₁ hs₁).restrict hu₁ hv₁) = ((I.restrict hr₂ hs₂).restrict hu₂ hv₂) := rfl
  rw [ht,he,h₂'] at h₁'
  have hm := congrArg (newtonMean hv) h₁'
  rw [newtonRestrict_mean,newtonRestrict_mean] at hm
  exact hm.symm

#print axioms tangent_pivot_from_overlap
#print axioms ambient_log_mean_on_overlap

end
end CoupledNewtonData
end BasinCrisis
