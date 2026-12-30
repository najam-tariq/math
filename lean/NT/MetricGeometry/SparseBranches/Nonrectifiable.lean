import NT.MetricGeometry.SparseBranches.SmallBallMass

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace SparseBranching
noncomputable section

theorem limitLaw_singleton (p : TowerLimit) : limitLaw {p}=0 := by
  have h : limitLaw (project 0 ⁻¹' {project 0 p})=0 := by
    rw [← Measure.map_apply (project_measurable 0) (.singleton _),limitLaw_map_project,
      levelLaw_singleton]
  exact measure_mono_null (singleton_subset_iff.mpr
    (show p∈project 0 ⁻¹' {project 0 p} from rfl)) h

def densityFactor (n : ℕ) : ℝ≥0∞ := 8*(1/2:ℝ≥0∞)^n.sqrt

lemma densityFactor_ne_zero (n : ℕ) : densityFactor n≠0 :=
  (ENNReal.mul_pos (by simp) (pow_ne_zero _ (by simp))).ne'

lemma densityFactor_ne_top (n : ℕ) : densityFactor n≠∞ := by
  unfold densityFactor
  exact ENNReal.mul_ne_top (by simp) (by simp)

lemma densityFactor_tendsto_zero :
    Tendsto (fun k : ℕ => densityFactor (k^2)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he : ENNReal.ofReal (1/2:ℝ)=(1/2:ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  simpa only [densityFactor,Nat.sqrt_eq',ENNReal.ofReal_zero,mul_zero,
    ENNReal.ofReal_mul (show (0:ℝ)≤8 by norm_num),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow (show (0:ℝ)≤1/2 by norm_num),he] using
    ENNReal.tendsto_ofReal ((tendsto_const_nhds (x:=(8:ℝ))).mul h)

theorem limitLaw_smallSet_le (n : ℕ) (S : Set TowerLimit)
    (hS : Metric.ediam S≤ENNReal.ofReal (radius n/4)) :
    limitLaw S≤densityFactor n*Metric.ediam S := by
  by_cases hE : S.Nonempty
  · obtain ⟨p,hp⟩ := hE
    by_cases hd : Metric.ediam S=0
    · have hs : S ⊆ {p} := fun q hq => Metric.ediam_eq_zero_iff.mp hd hq hp
      rw [hd,mul_zero]
      exact (measure_mono hs).trans_eq (limitLaw_singleton p)
    · have hfin : Metric.ediam S≠∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
      let d := (Metric.ediam S).toReal
      have he : ENNReal.ofReal d=Metric.ediam S := ENNReal.ofReal_toReal hfin
      have hpos : 0<d := ENNReal.toReal_pos hd hfin
      have hdn : d≤radius n/4 := by
        rw [← he] at hS
        exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (radius_pos n).le (by norm_num))).mp hS
      have hsub : S ⊆ Metric.ball p (2*d) := by
        intro q hq
        have h := Metric.edist_le_ediam_of_mem hq hp
        rw [edist_dist,← he] at h
        have hle := (ENNReal.ofReal_le_ofReal_iff hpos.le).mp h
        change dist q p<2*d
        linarith only [hle,hpos]
      have hb := limitLaw_smallBall_le n p (r:=2*d) (by linarith only [hdn])
      refine (measure_mono hsub).trans (hb.trans_eq ?_)
      rw [show 2*(2*d)=4*d by ring,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,he]
      unfold densityFactor
      rw [← mul_assoc 2 4, show (2*4:ℝ≥0∞)=8 by norm_num]
      ac_rfl
  · rw [Set.not_nonempty_iff_eq_empty.mp hE,measure_empty]
    exact bot_le

/-- At each level the small-set bound gives a global comparison
with Hausdorff length, with a prefactor tending to zero. -/
theorem limitLaw_le_hausdorff (n : ℕ) (S : Set TowerLimit) :
    limitLaw S≤densityFactor n*μH[1] S := by
  let c := densityFactor n
  have hc₀ : c≠0 := densityFactor_ne_zero n
  have hct : c≠∞ := densityFactor_ne_top n
  have hle : c⁻¹ • limitLaw ≤ μH[1] := by
    apply Measure.le_hausdorffMeasure _ _ (ENNReal.ofReal (radius n/4))
      (ENNReal.ofReal_pos.mpr (by linarith [radius_pos n]))
    intro T hT
    rw [ENNReal.rpow_one,Measure.smul_apply,smul_eq_mul]
    have hsmall := limitLaw_smallSet_le n T hT
    calc
      _ ≤ c⁻¹ * (c * Metric.ediam T) := by exact mul_le_mul_right hsmall c⁻¹
      _ = _ := ENNReal.inv_mul_cancel_left hc₀ hct
  have h := mul_le_mul_right (hle S) c
  rw [Measure.smul_apply,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel hc₀ hct,one_mul] at h
  exact h

/-- Every set of finite Hausdorff length has zero outer probability. -/
theorem limitLaw_zero_of_hausdorff_one_ne_top (S : Set TowerLimit) (hS : μH[1] S≠∞) :
    limitLaw S=0 := by
  have ht : Tendsto (fun k : ℕ => densityFactor (k^2)*μH[1] S) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const densityFactor_tendsto_zero (Or.inr hS)
  exact le_antisymm (ge_of_tendsto' ht (fun k => limitLaw_le_hausdorff (k^2) S)) bot_le

theorem limitLaw_of_bounded_curve (f : ℝ → TowerLimit) (S : Set ℝ) (K : ℝ≥0)
    (hf : LipschitzOnWith K f S) {a b : ℝ} (hS : S ⊆ Icc a b) :
    limitLaw (f '' S)=0 := by
  apply limitLaw_zero_of_hausdorff_one_ne_top
  apply ne_top_of_le_ne_top _ (hf.hausdorffMeasure_image_le (d:=1) zero_le_one)
  rw [ENNReal.rpow_one,hausdorffMeasure_real]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hS))

theorem limitLaw_of_curve (f : ℝ → TowerLimit) (S : Set ℝ) (K : ℝ≥0)
    (hf : LipschitzOnWith K f S) : limitLaw (f '' S)=0 := by
  have he : S=⋃ n : ℕ, S ∩ Icc (-(n:ℝ)) (n:ℝ) := by
    ext x
    simp only [mem_iUnion,mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_ge |x|
      exact ⟨n,hx,abs_le.mp hn⟩
    · rintro ⟨_,hx,_⟩
      exact hx
  nth_rw 1 [he]
  rw [image_iUnion]
  exact measure_iUnion_null fun n => limitLaw_of_bounded_curve f _ K
    (hf.mono inter_subset_left) inter_subset_right

/-- Countably many Lipschitz images of subsets of the real line
carry none of the reference measure. -/
theorem limitLaw_countable_curves_zero (f : ℕ → ℝ → TowerLimit) (S : ℕ → Set ℝ)
    (K : ℕ → ℝ≥0) (h : ∀ k, LipschitzOnWith (K k) (f k) (S k)) :
    limitLaw (⋃ k, f k '' S k)=0 :=
  measure_iUnion_null fun k => limitLaw_of_curve (f k) (S k) (K k) (h k)

#print axioms limitLaw_le_hausdorff
#print axioms limitLaw_zero_of_hausdorff_one_ne_top
#print axioms limitLaw_countable_curves_zero

end
end SparseBranching
