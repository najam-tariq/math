import NT.MetricGeometry.SparseBranches.LocalFiberAverage

open Set Filter MeasureTheory
open scoped ENNReal BigOperators
namespace SparseBranching
noncomputable section

lemma localFiber_integrand_measurable {f : TowerLimit→ℝ} (hf : Continuous f) :
    Measurable (fun p : ℝ × (BitStream×BitStream) =>
      edist (f (horizontalCurve p.2.1 p.1)) (f (horizontalCurve p.2.2 p.1))) := by
  have h₁ : Continuous (fun p : ℝ × (BitStream×BitStream) => f (horizontalCurve p.2.1 p.1)) :=
    hf.comp (horizontalCurve_joint_continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have h₂ : Continuous (fun p : ℝ × (BitStream×BitStream) => f (horizontalCurve p.2.2 p.1)) :=
    hf.comp (horizontalCurve_joint_continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  exact (h₁.edist h₂).measurable

lemma gradientSlab_mono (g : TowerLimit→ℝ≥0∞) (b : BitStream) {a d a' d' : ℝ}
    (ha : a'≤a) (hd : d≤d') : gradientSlab g a d b≤gradientSlab g a' d' b :=
  lintegral_mono_set (Icc_subset_Icc ha hd)

/-- On a restricted base interval and two admissible prefix laws,
the horizontal-level fiber comparison is controlled by the single
larger metric-ball gradient integral. -/
theorem localFiber_integral_le_ball {f : TowerLimit→ℝ} {g : TowerLimit→ℝ≥0∞}
    (hf : Continuous f) (hg : IsHorizontalUpperControl f g)
    {n : ℕ} {x : RealPosition} {b c d : BitStream}
    (hc : LocalStream n x 2 b c) (hd : LocalStream n x 2 b d)
    {u ρ : ℝ} (hu : 0≤u) (hn : radius n≤2*u)
    (hgeo : ∀ t : RealPosition, dist t x≤6*u →
      ∀ z : BitStream, LocalStream n x 2 b z →
        horizontalSheet z t ∈ Metric.ball (horizontalSheet b x) ρ) :
    (∫⁻ t in Metric.closedBall x u, ∫⁻ z : BitStream×BitStream,
      edist (f (horizontalSheet z.1 t)) (f (horizontalSheet z.2 t))
        ∂((prefixLaw n.sqrt c).prod (prefixLaw n.sqrt d)) ∂intervalLaw)≤
      ENNReal.ofReal (108*u)*((prefixWeight n.sqrt)⁻¹*
        ∫⁻ q in Metric.ball (horizontalSheet b x) ρ, g q ∂limitLaw) := by
  let a := x.val-u
  let e := x.val+u
  let G := (prefixWeight n.sqrt)⁻¹*∫⁻ q in Metric.ball (horizontalSheet b x) ρ, g q ∂limitLaw
  let s := localizedRadius n x u
  let μ := (prefixLaw n.sqrt c).prod (prefixLaw n.sqrt d)
  let F (y : ℝ) := ∫⁻ z : BitStream×BitStream,
    edist (f (horizontalCurve z.1 y)) (f (horizontalCurve z.2 y)) ∂μ
  have hFm : Measurable F := (localFiber_integrand_measurable hf).lintegral_prod_right'
  have hF (t : RealPosition) :
      F t.val = ∫⁻ z : BitStream×BitStream,
        edist (f (horizontalSheet z.1 t)) (f (horizontalSheet z.2 t)) ∂μ := by
    simp only [F,horizontalCurve_at]
  have heq : (∫⁻ t in Metric.closedBall x u, ∫⁻ z : BitStream×BitStream,
      edist (f (horizontalSheet z.1 t)) (f (horizontalSheet z.2 t)) ∂μ ∂intervalLaw)=
      ∫⁻ t in Metric.closedBall x u,F t.val ∂intervalLaw :=
    lintegral_congr fun t => (hF t).symm
  change (∫⁻ t in Metric.closedBall x u, ∫⁻ z : BitStream×BitStream,
      edist (f (horizontalSheet z.1 t)) (f (horizontalSheet z.2 t)) ∂μ ∂intervalLaw)≤_
  rw [heq,← lintegral_map hFm intervalVal_embedding.measurable,intervalLaw_restrict_window]
  let A (j : ℕ) (y : ℝ) := prefixMeanWindow g n.sqrt (spliceBits c d j) (s j) y+
      prefixMeanWindow g n.sqrt (spliceBits c d (j+1)) (s j) y
  have hA (j : ℕ) : Measurable (A j) :=
    (prefixMeanWindow_measurable hg.1 _ _ _).add (prefixMeanWindow_measurable hg.1 _ _ _)
  have hpoint : ∀ y∈Icc a e ∩ Icc (0:ℝ) 1, F y≤∑' j, A j y := by
    intro y hy
    let t : RealPosition := ⟨y,hy.2⟩
    have ht : dist t x≤u := by
      change |y-x.val|≤u
      exact abs_le.mpr ⟨by linarith only [hy.1.1],by linarith only [hy.1.2]⟩
    change F t.val ≤ _
    rw [hF]
    exact localFiber_average_pointwise hf hg hc hd hu hn ht
  have hB : (∫⁻ y in Icc a e ∩ Icc (0:ℝ) 1,F y)≤∫⁻ y in Icc a e, ∑' j,A j y :=
    (setLIntegral_mono' (measurableSet_Icc.inter measurableSet_Icc) hpoint).trans
      (lintegral_mono_set inter_subset_left)
  apply hB.trans
  rw [lintegral_tsum (fun j => (hA j).aemeasurable)]
  have hslab (j k : ℕ) :
      (∫⁻ z, gradientSlab g (a-s j) (e+s j) z ∂prefixLaw n.sqrt (spliceBits c d k))≤G := by
    let aa := x.val-6*u
    let dd := x.val+6*u
    have hj := localizedRadius_le n x hu hn j
    have ha : aa≤a-s j := by dsimp only [aa,a]; linarith only [hj]
    have hdd : e+s j≤dd := by dsimp only [dd,e]; linarith only [hj]
    refine (lintegral_mono (fun z => gradientSlab_mono g z ha hdd)).trans ?_
    apply gradientSlab_prefix_le_ball hg.1 (hc.splice hd k)
    intro t ht q hq
    apply hgeo t _ q hq
    change |t.val-x.val|≤6*u
    exact abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hI (j k : ℕ) :
      (∫⁻ y in Icc a e, prefixMeanWindow g n.sqrt (spliceBits c d k) (s j) y)≤
        ENNReal.ofReal (2*s j)*G :=
    (prefixMeanWindow_integral_le hg.1 _ _ _ a e).trans
      (mul_le_mul_right (hslab j k) _)
  have hterm (j : ℕ) : (∫⁻ y in Icc a e,A j y)≤4*(ENNReal.ofReal (s j)*G) := by
    unfold A
    rw [lintegral_add_left (prefixMeanWindow_measurable hg.1 _ _ _)]
    apply (add_le_add (hI j j) (hI j (j+1))).trans_eq
    rw [← two_mul,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat,
      ← mul_assoc (2:ℝ≥0∞),← mul_assoc (2:ℝ≥0∞) 2]
    norm_num [mul_assoc]
  change (∑' j, ∫⁻ y in Icc a e,A j y)≤ENNReal.ofReal (108*u)*G
  calc
    _ ≤ ∑' j, 4*(ENNReal.ofReal (s j)*G) := ENNReal.tsum_le_tsum hterm
    _ = 4*((∑' j, ENNReal.ofReal (s j))*G) := by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
    _ ≤ 4*(ENNReal.ofReal (27*u)*G) :=
      mul_le_mul_right (mul_le_mul_left (localizedRadius_sum_le n x hu hn) _) _
    _ = _ := by
      rw [← mul_assoc]
      have he : (4:ℝ≥0∞)*ENNReal.ofReal (27*u)=ENNReal.ofReal (108*u) := by
        rw [← show ENNReal.ofReal (4:ℝ)=4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),show (4:ℝ)*(27*u)=108*u by ring]
      rw [he]

#print axioms localFiber_integral_le_ball

end
end SparseBranching
