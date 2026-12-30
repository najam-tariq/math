import NT.NetworkScience.CascadeWindows.Density
import NT.NetworkScience.CascadeWindows.EdgeCylinders

open Set Filter MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal NNReal BigOperators unitInterval

namespace Watts

/-- The exact threshold law. The left endpoint can be omitted
because an absolutely continuous density has no atom there. -/
noncomputable def thresholdMeasure (L : Law) : Measure ℝ :=
  (volume.withDensity (fun t => ENNReal.ofReal (L.density t))).restrict (Ioc 0 1)

theorem threshold_density_mass (L : Law) {s : ℝ} (hs : s ∈ Icc 0 1) :
    volume.withDensity (fun t => ENNReal.ofReal (L.density t)) (Ioc 0 s) =
      ENNReal.ofReal (∫ t in (0:ℝ)..s, L.density t) := by
  rw [withDensity_apply _ measurableSet_Ioc, intervalIntegral.integral_of_le hs.1]
  symm
  apply ofReal_integral_eq_lintegral_ofReal
  · exact (L.smooth.continuous.intervalIntegrable 0 s).1
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 s) measurableSet_Ioc] with t ht
    exact L.nonneg t ⟨ht.1.le,ht.2.trans hs.2⟩

instance thresholdMeasure_probability (L : Law) : IsProbabilityMeasure (thresholdMeasure L) where
  measure_univ := by
    rw [thresholdMeasure,restrict_apply_univ,threshold_density_mass L (by simp),L.total,
      ENNReal.ofReal_one]

theorem thresholdMeasure_positive_ae (L : Law) : ∀ᵐ t ∂thresholdMeasure L, 0<t := by
  exact (ae_restrict_mem (μ:=volume.withDensity (fun t => ENNReal.ofReal (L.density t)))
    measurableSet_Ioc).mono fun _ ht => ht.1

theorem thresholdMeasure_cdf (L : Law) {s : ℝ} (hs : s ∈ Icc 0 1) :
    thresholdMeasure L (Iic s) = ENNReal.ofReal (∫ t in (0:ℝ)..s, L.density t) := by
  rw [thresholdMeasure,Measure.restrict_apply measurableSet_Iic]
  have he : Iic s ∩ Ioc (0:ℝ) 1=Ioc 0 s := by
    ext t
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,⟨h.1,h.2.trans hs.2⟩⟩⟩
  rw [he]
  exact threshold_density_mass L hs

theorem thresholdMeasure_vulnerability (L : Law) {k : ℕ} (hk : 0 < k) :
    thresholdMeasure L (Iic (cut k)) = ENNReal.ofReal (vulnerability L k) :=
  thresholdMeasure_cdf L ⟨(cut_pos hk).le,by
    simpa only [cut,Nat.cast_one,div_one] using
      cut_antitone (show 1 ≤ k by omega) (show 0 < (1:ℕ) by decide)⟩

/-- The actual binomial graph times one independent threshold per vertex. -/
noncomputable def markedGraphMeasure (V : Type*) [Fintype V]
    (p : I) (L : Law) : Measure (SimpleGraph V × (V → ℝ)) :=
  (SimpleGraph.binomialRandom V p).prod (Measure.pi fun _ : V => thresholdMeasure L)

instance markedGraphMeasure_probability (V : Type*) [Fintype V] (p : I) (L : Law) :
    IsProbabilityMeasure (markedGraphMeasure V p L) := by
  unfold markedGraphMeasure
  infer_instance

/-- Joint probability of exact prescribed edge outcomes and
independent threshold tests at finitely many specified vertices.
The threshold tests may use a different prescribed degree at each vertex. -/
theorem marked_edge_and_threshold_rectangle {V : Type*} [Fintype V]
    (p : I) (L : Law) (A D : Finset (Sym2 V)) (hAD : Disjoint A D)
    (hA : ∀ e∈A, ¬e.IsDiag) (hD : ∀ e∈D, ¬e.IsDiag)
    (U : Finset V) (d : V → ℕ) (hd : ∀ v∈U, 0<d v) :
    markedGraphMeasure V p L
      (edgeCylinder A D ×ˢ (↑U : Set V).pi (fun v => Iic (cut (d v)))) =
      ((toNNReal p : ℝ≥0∞)^A.card*(toNNReal (σ p) : ℝ≥0∞)^D.card)*
        ∏ v ∈ U, ENNReal.ofReal (vulnerability L (d v)) := by
  rw [markedGraphMeasure,Measure.prod_prod,binomial_edge_cylinder p A D hAD hA hD,
    Measure.pi_pi_finset]
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  exact thresholdMeasure_vulnerability L (hd v hv)

#print axioms marked_edge_and_threshold_rectangle

end Watts
