import NT.DynamicalSystems.InformationDimension.StoppingCylinders
import NT.DynamicalSystems.InformationDimension.AngularFootprint
import NT.DynamicalSystems.InformationDimension.AnnularCount

open Set Real MeasureTheory
open scoped Classical ENNReal

namespace FOY
noncomputable section

variable (B : Strips)

def radialCylinder (w : List Bool) : Set ℝ := B.mapWord w '' Icc 0 1

def stoppedScale (C ε : ℝ) := log (1/(C*ε))

theorem stoppedScale_exp {C ε : ℝ} (hC : 0<C) (hε : 0<ε) :
    exp (-stoppedScale C ε)=C*ε := by
  rw [stoppedScale,exp_neg,exp_log (div_pos (by norm_num) (mul_pos hC hε)),one_div,inv_inv]

theorem radialCylinder_subset (w : List Bool) : radialCylinder B w ⊆ Icc 0 1 := by
  rintro _ ⟨x,hx,rfl⟩
  exact B.mapWord_normalized hx w

theorem radialCylinder_diam {t : ℝ} {w : List Bool} (hw : B.Stops t w) :
    ∀ x∈radialCylinder B w, ∀ y∈radialCylinder B w, |x-y|≤exp (-t) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have hxy : |x-y|≤1 := abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hy.1,hx.2]⟩
  rw [B.mapWord_difference,abs_mul,abs_of_pos (B.span_pos w)]
  have H := mul_le_of_le_one_right (B.span_pos w).le hxy
  exact H.trans (exp_le_exp.mpr (neg_le_neg hw.1))

/-- The two actual fixed-grid geometric bounds apply uniformly
to every cylinder at the same stopping scale. -/
theorem cells_meeting_cylinder {C : ℝ} (hC : 0<C) :
    ∃ K : ℕ, ∀ {ε : ℝ}, 0<ε → ε≤1 → ∀ {w : List Bool},
      B.Stops (stoppedScale C ε) w →
      ∃ T : Finset (ℤ×ℤ), gridIndex ε '' annularStrip (radialCylinder B w) ⊆ (T : Set (ℤ×ℤ)) ∧
        (T.card:ℝ)≤2*K/ε := by
  obtain ⟨K,hK⟩ := annular_cell_count hC.le
  refine ⟨K,fun {ε} hε hε₁ {w} hw => hK hε hε₁ _ (radialCylinder_subset B w) ?_⟩
  simpa only [stoppedScale_exp hC hε] using radialCylinder_diam B hw

theorem cylinders_have_separate_cells {C ε : ℝ} (hC : 0<C) (hε : 0<ε)
    (hGap : sqrt 2≤B.gap*C) {u v : List Bool} (hu : B.Stops (stoppedScale C ε) u)
    (hv : B.Stops (stoppedScale C ε) v) (hne : u≠v) :
    Disjoint (gridIndex ε '' annularStrip (radialCylinder B u))
      (gridIndex ε '' annularStrip (radialCylinder B v)) := by
  apply Set.disjoint_left.mpr
  rintro j ⟨_,⟨_,⟨x,hx,rfl⟩,θ,_,rfl⟩,h₁⟩ ⟨_,⟨_,⟨y,hy,rfl⟩,φ,_,rfl⟩,h₂⟩
  have hg : sqrt 2*ε ≤ B.gap*exp (-(stoppedScale C ε)) := by
    rw [stoppedScale_exp hC hε,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hGap hε.le
  exact B.no_grid_collision hε hg hu hv hne hx hy θ φ (h₁.trans h₂.symm)

#print axioms cells_meeting_cylinder
#print axioms cylinders_have_separate_cells

end
end FOY
