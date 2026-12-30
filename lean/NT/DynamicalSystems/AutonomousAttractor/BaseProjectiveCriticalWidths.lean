import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveCriticalCrossings
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

private theorem sineInverse_hasDerivAt {r : ℝ} (hr : |r| < 1) :
    HasDerivAt sineInverse (initialLevelSpeed r) r := by
  exact (Real.hasDerivAt_arcsin (abs_lt.mp hr).1.ne' (abs_lt.mp hr).2.ne).div_const _

private theorem inverseSpeed_norm_le_one {r : ℝ} (hr : r∈Icc (-15/16:ℝ) (15/16)) :
    ‖initialLevelSpeed r‖ ≤ 1 := by
  have hr' : |r| ≤ (15/16:ℝ) := abs_le.mpr ⟨by linarith [hr.1],hr.2⟩
  have hsq : r^2 ≤ (15/16:ℝ)^2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 15/16)]; exact hr')
  have hbase : (1/4:ℝ)^2 ≤ 1-r^2 := by nlinarith
  have hpos : 0 < 1-r^2 := by nlinarith
  have hs : 1/4 ≤ Real.sqrt (1-r^2) := by
    have h₁ : (Real.sqrt (1-r^2))^2=1-r^2 := Real.sq_sqrt hpos.le
    exact (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (h₁.symm ▸ hbase)
  have hsp : 0 ≤ initialLevelSpeed r := by unfold initialLevelSpeed; positivity
  have hdiv : 1/Real.sqrt (1-r^2) ≤ 4 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/4) hs
    norm_num at h ⊢
    exact h
  rw [Real.norm_eq_abs,abs_of_nonneg hsp,initialLevelSpeed]
  exact (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr (by linarith [Real.pi_gt_three])

theorem sineInverse_abs_sub_le {l r : ℝ} (hl : l∈Icc (-15/16:ℝ) (15/16))
    (hr : r∈Icc (-15/16:ℝ) (15/16)) :
    |sineInverse r-sineInverse l| ≤ |r-l| := by
  have hder : ∀ t∈Icc (-15/16:ℝ) (15/16),
      HasDerivWithinAt sineInverse (initialLevelSpeed t) (Icc (-15/16) (15/16)) t := by
    intro t ht
    exact (sineInverse_hasDerivAt (abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)).hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hder (fun _ ht => inverseSpeed_norm_le_one ht) (convex_Icc _ _) hl hr
  simpa only [Real.norm_eq_abs,one_mul] using h

theorem initialBandRadius_width_bound {b : ℝ} (hb : 24 ≤ b) :
    2*initialBandRadius b ≤ 3/b := by
  have ht : 0≤3/b := by positivity
  have ht₁ : 3/b≤1 := (div_le_iff₀ (by linarith : 0<b)).mpr (by linarith)
  have ha := Real.arcsin_mem_Icc (3/b)
  have h := Real.mul_abs_le_abs_sin (abs_le.mpr ha)
  rw [abs_of_nonneg (Real.arcsin_nonneg.mpr ht),Real.sin_arcsin (by linarith) ht₁,abs_of_nonneg ht] at h
  have he : 2/Real.pi * Real.arcsin (3/b) = 2*initialBandRadius b := by
    unfold initialBandRadius
    ring
  rwa [he] at h

/-- Uniform width of each of the actual initial critical components.
The lift spans less than one period, so the difference of its
endpoints is its ordinary circle-arc length. -/
theorem initialArc_width_le (b τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    (i : InitialArcLabel) :
    initialEndpoint (initialBandRadius b) τ i true -
      initialEndpoint (initialBandRadius b) τ i false ≤ 3/b := by
  let δ := initialBandRadius b
  have hδ := initialBandRadius_pos_le hb
  let l := initialLevel i.1 τ-δ
  let r := initialLevel i.1 τ+δ
  have hbnd (side : Bool) :
      initialEndpointLevel δ τ (i.1,true) side ∈ Icc (-15/16:ℝ) (15/16) := by
    have h := initialEndpointLevel_bounds hδ.1.le hδ.2 hτ (i.1,true) side
    split at h <;> exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hl : l∈Icc (-15/16:ℝ) (15/16) := hbnd false
  have hr : r∈Icc (-15/16:ℝ) (15/16) := hbnd true
  have hstd : ∀ t∈Icc (-15/16:ℝ) (15/16),
      HasDerivWithinAt sineInverse (initialLevelSpeed t) (Icc (-15/16) (15/16)) t := by
    intro t ht
    exact (sineInverse_hasDerivAt (abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)).hasDerivWithinAt
  have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hstd (fun t ht => inverseSpeed_norm_le_one ht) (convex_Icc _ _) hl hr
  have he : r-l=2*δ := by dsimp [l,r]; ring
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,he,abs_of_pos (by linarith [hδ.1] : 0<2*δ)] at hnorm
  have hbound : sineInverse r-sineInverse l ≤ 3/b :=
    ((le_abs_self _).trans hnorm).trans (initialBandRadius_width_bound hb)
  obtain ⟨p,a⟩ := i
  cases a
  · change (1/2-sineInverse l)-(1/2-sineInverse r) ≤ 3/b
    linarith only [hbound]
  · exact hbound

#print axioms initialArc_width_le

end
end AutonomousStrange.BaseProjective
