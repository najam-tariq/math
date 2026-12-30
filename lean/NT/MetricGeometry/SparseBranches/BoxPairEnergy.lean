import NT.MetricGeometry.SparseBranches.LocalFiberIntegral

open Set Filter MeasureTheory
open scoped ENNReal BigOperators
namespace SparseBranching
noncomputable section

def pairEnergy (f : TowerLimit→ℝ) (μ ν : Measure TowerLimit) : ℝ≥0∞ :=
  ∫⁻ p, ∫⁻ q, edist (f p) (f q) ∂ν ∂μ

lemma pairEnergy_mono (f : TowerLimit→ℝ) {μ μ' ν ν' : Measure TowerLimit}
    (hμ : μ≤μ') (hν : ν≤ν') : pairEnergy f μ ν≤pairEnergy f μ' ν' :=
  lintegral_mono' hμ (fun _ => lintegral_mono' hν (fun _ => le_rfl))

lemma pairEnergy_inner_measurable {f : TowerLimit→ℝ} (hf : Continuous f)
    (ν : Measure TowerLimit) [SFinite ν] :
    Measurable (fun p => ∫⁻ q, edist (f p) (f q) ∂ν) :=
  ((hf.comp continuous_fst).edist (hf.comp continuous_snd)).measurable.lintegral_prod_right'

lemma ae_baseBox (x : RealPosition) (u : ℝ) (σ : Measure BitStream) [SFinite σ] :
    ∀ᵐ p ∂((intervalLaw.restrict (Metric.closedBall x u)).prod σ), p.1∈Metric.closedBall x u := by
  have hm : MeasurableSet (Prod.fst ⁻¹' Metric.closedBall x u : Set (RealPosition×BitStream)) :=
    Metric.isClosed_closedBall.measurableSet.preimage measurable_fst
  apply (Measure.ae_prod_mem_iff_ae_ae_mem hm).mpr
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with t ht
  exact ae_of_all _ fun _ => ht

lemma baseBox_mass_le (x : RealPosition) (u : ℝ) :
    intervalLaw.restrict (Metric.closedBall x u) univ≤ENNReal.ofReal (2*u) := by
  rw [Measure.restrict_apply_univ,intervalLaw_apply,← Real.volume_closedBall x.val u]
  apply measure_mono
  rintro _ ⟨t,ht,rfl⟩
  exact ht

lemma horizontal_edist_le_slab {f : TowerLimit→ℝ} {g : TowerLimit→ℝ≥0∞}
    (hg : IsHorizontalUpperControl f g) (b : BitStream)
    {a d : ℝ} (t y : RealPosition) (ht : t.val∈Icc a d) (hy : y.val∈Icc a d) :
    edist (f (horizontalSheet b t)) (f (horizontalSheet b y))≤gradientSlab g a d b := by
  have h := hg.2 b t y
  have he : (∫⁻ z in uIcc t.val y.val, g (horizontalCurve b z)) =
      ∫⁻ z in uIcc t.val y.val, clampedGradient g b z := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro z hz
    have hz' : z∈Icc (0:ℝ) 1 := uIcc_subset_Icc t.property y.property hz
    change g (horizontalCurve b z)=(Icc (0:ℝ) 1).indicator (g ∘ horizontalCurve b) z
    rw [indicator_of_mem hz']
    rfl
  exact h.trans (he.le.trans (lintegral_mono_set (uIcc_subset_Icc ht hy)))

/-- Compare pairs in two full arclength boxes. The fiber motion is
integrated at the first base coordinate, then the second stream is
followed horizontally to the second endpoint. -/
theorem box_pairEnergy_le_ball {f : TowerLimit→ℝ} {g : TowerLimit→ℝ≥0∞}
    (hf : Continuous f) (hg : IsHorizontalUpperControl f g)
    {n : ℕ} {x : RealPosition} {b : BitStream}
    (s t : AccessibleSheet n x 2 (finiteBits n b)) {u ρ : ℝ}
    (hu : 0≤u) (hn : radius n≤2*u)
    (hgeo : ∀ y : RealPosition, dist y x≤6*u →
      ∀ c : BitStream, LocalStream n x 2 b c →
        horizontalSheet c y∈Metric.ball (horizontalSheet b x) ρ) :
    pairEnergy f (localBoxLaw s u) (localBoxLaw t u)≤
      ENNReal.ofReal (220*u^2)*((prefixWeight n.sqrt)⁻¹*
        ∫⁻ q in Metric.ball (horizontalSheet b x) ρ, g q ∂limitLaw) := by
  let I := intervalLaw.restrict (Metric.closedBall x u)
  let σ := prefixLaw n.sqrt (extendSheet s.val)
  let τ := prefixLaw n.sqrt (extendSheet t.val)
  let a := x.val-6*u
  let d := x.val+6*u
  let G := (prefixWeight n.sqrt)⁻¹*∫⁻ q in Metric.ball (horizontalSheet b x) ρ,g q ∂limitLaw
  let V (y : RealPosition) (c e : BitStream) :=
    edist (f (horizontalSheet c y)) (f (horizontalSheet e y))
  let A (z : RealPosition×BitStream) := ∫⁻ e, V z.1 z.2 e ∂τ
  let W (e : BitStream) := gradientSlab g a d e
  have hs : LocalStream n x 2 b (extendSheet s.val) := by
    intro j hj
    exact (congrFun (finiteBits_extendSheet n s.val) j).trans (s.property j hj)
  have ht : LocalStream n x 2 b (extendSheet t.val) := by
    intro j hj
    exact (congrFun (finiteBits_extendSheet n t.val) j).trans (t.property j hj)
  have hW : (∫⁻ e, W e ∂τ)≤G := by
    apply gradientSlab_prefix_le_ball hg.1 ht
    intro y hy c hc
    apply hgeo y _ c hc
    change |y.val-x.val|≤6*u
    exact abs_le.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have hV : Measurable (fun z : (RealPosition×BitStream)×BitStream => V z.1.1 z.1.2 z.2) := by
    have h₁ : Continuous (fun z : (RealPosition×BitStream)×BitStream =>
        f (horizontalSheet z.1.2 z.1.1)) := hf.comp (streamPoint_continuous.comp continuous_fst)
    have h₂ : Continuous (fun z : (RealPosition×BitStream)×BitStream =>
        f (horizontalSheet z.2 z.1.1)) :=
      hf.comp (streamPoint_continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    exact (h₁.edist h₂).measurable
  have hAm : Measurable A := hV.lintegral_prod_right'
  have hm : I univ≤ENNReal.ofReal (2*u) := baseBox_mass_le x u
  have hF : (∫⁻ z, A z ∂(I.prod σ))≤ENNReal.ofReal (108*u)*G := by
    have hJoint : Measurable (fun p : RealPosition×(BitStream×BitStream) =>
        V p.1 p.2.1 p.2.2) := by
      exact hV.comp (((measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd))
    rw [lintegral_prod _ hAm.aemeasurable]
    have he (y : RealPosition) :
        (∫⁻ z, A (y,z) ∂σ)=∫⁻ z : BitStream×BitStream, V y z.1 z.2 ∂(σ.prod τ) := by
      unfold A
      exact lintegral_lintegral ((hJoint.comp (measurable_const.prodMk measurable_id)).aemeasurable)
    simp_rw [he]
    exact localFiber_integral_le_ball hf hg hs ht hu hn hgeo
  have hbox2 : localBoxLaw t u=(I.prod τ).map streamPoint := rfl
  have hI (z : RealPosition×BitStream) (hz : z.1∈Metric.closedBall x u) :
      (∫⁻ q, edist (f (streamPoint z)) (f q) ∂localBoxLaw t u)≤I univ*(A z+G) := by
    have hh : Measurable (fun q : TowerLimit => edist (f (streamPoint z)) (f q)) :=
      (continuous_const.edist hf).measurable
    rw [hbox2,lintegral_map hh streamPoint_continuous.measurable]
    have htJ : z.1.val∈Icc a d := by
      have h₀ : |z.1.val-x.val|≤u := hz
      rw [abs_le] at h₀
      exact ⟨by linarith only [h₀.1,hu],by linarith only [h₀.2,hu]⟩
    let K (e : BitStream) := V z.1 z.2 e+W e
    have hKm : Measurable K :=
      (hV.comp (measurable_const.prodMk measurable_id)).add (gradientSlab_measurable hg.1 _ _)
    have h₁ : ∀ᵐ q ∂I.prod τ, edist (f (streamPoint z)) (f (streamPoint q))≤K q.2 := by
      filter_upwards [ae_baseBox x u τ] with q hq
      have hqJ : q.1.val∈Icc a d := by
        have h₀ : |q.1.val-x.val|≤u := hq
        rw [abs_le] at h₀
        exact ⟨by linarith only [h₀.1,hu],by linarith only [h₀.2,hu]⟩
      have htri := edist_triangle (f (streamPoint z)) (f (horizontalSheet q.2 z.1)) (f (streamPoint q))
      exact htri.trans (add_le_add le_rfl (horizontal_edist_le_slab hg q.2 _ _ htJ hqJ))
    refine (lintegral_mono_ae h₁).trans ?_
    have he := lintegral_prod (fun p : RealPosition×BitStream => K p.2)
      (μ:=I) (ν:=τ) (hKm.comp measurable_snd).aemeasurable
    rw [he]
    change (∫⁻ _ : RealPosition, ∫⁻ y, K y ∂τ ∂I) ≤ _
    rw [lintegral_const,mul_comm _ (I univ)]
    unfold K
    have hVm : Measurable (fun e : BitStream => V z.1 z.2 e) :=
      hV.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_add_left hVm]
    exact mul_le_mul_right (add_le_add le_rfl hW) _
  unfold pairEnergy
  rw [show localBoxLaw s u=(I.prod σ).map streamPoint from rfl,
    lintegral_map (pairEnergy_inner_measurable hf _) streamPoint_continuous.measurable]
  refine (lintegral_mono_ae ((ae_baseBox x u σ).mono hI)).trans ?_
  rw [lintegral_const_mul _ (hAm.add measurable_const),lintegral_add_left hAm,lintegral_const]
  have hmass : (I.prod σ) univ=I univ := by
    rw [← univ_prod_univ,Measure.prod_prod,show σ univ=1 from measure_univ,mul_one]
  rw [hmass]
  calc
    _ ≤ ENNReal.ofReal (2*u)*(ENNReal.ofReal (108*u)*G+G*ENNReal.ofReal (2*u)) :=
      (mul_le_mul_left hm _).trans (mul_le_mul_right (add_le_add hF (mul_le_mul_right hm G)) _)
    _ = _ := by
      rw [mul_comm G (ENNReal.ofReal (2*u)),← add_mul,← ENNReal.ofReal_add (by positivity)
        (by positivity),← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

#print axioms box_pairEnergy_le_ball

end
end SparseBranching
