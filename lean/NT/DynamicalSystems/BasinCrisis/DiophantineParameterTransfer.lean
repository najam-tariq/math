import NT.DynamicalSystems.BasinCrisis.DiophantineAngles
import NT.DynamicalSystems.BasinCrisis.ConePlaqueBasinTransport

namespace BasinCrisis

open Set MeasureTheory
open scoped ENNReal

/-- If the continuation corrects the bare rotation parameter by a
function of Lipschitz constant less than one on the good set, its image
in the physical parameter is compact and has positive Lebesgue measure. -/
theorem diophantine_parameter_image_positive {a b τ : ℝ} (hab : a < b) (hτ : 1 < τ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (correction : ℝ → ℝ) (q : ℝ), 0 ≤ q → q < 1 →
      (∀ x ∈ Icc a b ∩ diophantineAngles γ τ, ∀ y ∈ Icc a b ∩ diophantineAngles γ τ,
        dist (correction x) (correction y) ≤ q * dist x y) →
      IsCompact ((fun x => x + correction x) '' (Icc a b ∩ diophantineAngles γ τ)) ∧
      0 < volume ((fun x => x + correction x) '' (Icc a b ∩ diophantineAngles γ τ)) := by
  obtain ⟨γ, hγ, hvol⟩ := diophantineAngles_positive_volume hab hτ
  refine ⟨γ, hγ, fun correction q hq hq₁ hsmall => ?_⟩
  let D := Icc a b ∩ diophantineAngles γ τ
  let nu := fun x => x + correction x
  change IsCompact (nu '' D) ∧ 0 < volume (nu '' D)
  have hcompact : IsCompact D :=
    isCompact_Icc.inter_right (isClosed_diophantineAngles γ τ)
  have hL : LipschitzOnWith (Real.toNNReal q) correction D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Real.coe_toNNReal _ hq] using hsmall x hx y hy
  have hNu : ContinuousOn nu D := continuousOn_id.add hL.continuousOn
  refine ⟨hcompact.image_of_continuousOn hNu, ?_⟩
  have hgap : 0 < 1 - q := sub_pos.mpr hq₁
  have hbnd (x : ℝ) (hx : x ∈ D) (y : ℝ) (hy : y ∈ D) :
      dist x y ≤ (1 - q)⁻¹ * dist (nu x) (nu y) := by
    have he := hsmall x hx y hy
    have htri : dist x y ≤ dist (nu x) (nu y) + dist (correction x) (correction y) := by
      simp only [Real.dist_eq]
      calc
        |x - y| = |(nu x - nu y) - (correction x - correction y)| :=
          congrArg abs (by dsimp [nu]; ring)
        _ ≤ _ := by
          rw [sub_eq_add_neg (nu x - nu y)]
          simpa only [abs_neg] using abs_add_le (nu x - nu y) (-(correction x - correction y))
    rw [← div_eq_inv_mul, le_div_iff₀ hgap]
    nlinarith
  have hm := length_le_inverse_lipschitz_image D nu (inv_nonneg.mpr hgap.le) hbnd
  by_contra! hh
  have hz : volume (nu '' D) = 0 := le_antisymm hh bot_le
  rw [hz, mul_zero] at hm
  exact (not_le_of_gt hvol) hm

#print axioms diophantine_parameter_image_positive

end BasinCrisis
