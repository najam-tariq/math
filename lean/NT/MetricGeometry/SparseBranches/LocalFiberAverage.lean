import NT.MetricGeometry.SparseBranches.LocalFiberCosts

open Set Filter MeasureTheory
open scoped ENNReal BigOperators
namespace SparseBranching
noncomputable section

lemma leg_integral_le_streamWindow (g : TowerLimit→ℝ≥0∞) (z w : RealPosition)
    (b : BitStream) {s : ℝ} (hs : 0≤s) (hw : |z.val-w.val|≤s) :
    (∫⁻ t in uIcc z.val w.val, g (horizontalCurve b t))≤streamWindow g s z.val b := by
  rw [streamWindow,windowKernel_row]
  have h1 : (∫⁻ t in uIcc z.val w.val, g (horizontalCurve b t)) =
      ∫⁻ t in uIcc z.val w.val, clampedGradient g b t := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    have ht' : t∈Icc (0:ℝ) 1 := uIcc_subset_Icc z.property w.property ht
    change g (horizontalCurve b t)=(Icc (0:ℝ) 1).indicator (g ∘ horizontalCurve b) t
    rw [indicator_of_mem ht']
    rfl
  rw [h1]
  apply lintegral_mono_set
  apply uIcc_subset_Icc
  · exact ⟨by linarith only [hs],by linarith only [hs]⟩
  · have h := abs_le.mp hw
    exact ⟨by linarith only [h.2],by linarith only [h.1]⟩

lemma exists_local_wormholes {n : ℕ} {x t : RealPosition} {b c d : BitStream}
    (hc : LocalStream n x 2 b c) (hd : LocalStream n x 2 b d)
    {u : ℝ} (_hu : 0≤u) (hn : radius n≤2*u) (ht : dist t x≤u) :
    ∃ w : ℕ→RealPosition, (∀ j, w j∈bitWormholes j) ∧
      ∀ j, c j≠d j → |t.val-(w j).val|≤localizedRadius n x u j := by
  classical
  let T := reachableIndices n x 2
  let w (j : ℕ) := if hj : j∈T then Classical.choose (reachableIndices_near_birth n x 2 j hj)
    else chosenWormhole t j
  refine ⟨w,?_,?_⟩
  · intro j
    by_cases hj : j∈T
    · simpa only [w,dif_pos hj] using (Classical.choose_spec (reachableIndices_near_birth n x 2 j hj)).1
    · simpa only [w,dif_neg hj] using chosenWormhole_mem t j
  · intro j hcd
    by_cases hj : j∈T
    · have hr : j∈reachableIndices n x 2 := hj
      rw [localizedRadius_old_support n x u hr]
      have hnear := (Classical.choose_spec (reachableIndices_near_birth n x 2 j hr)).2
      have he : |x.val-(w j).val|<(2:ℝ)*radius n := by simpa only [w,dif_pos hj,Nat.cast_ofNat] using hnear
      have htri := abs_sub_le t.val x.val (w j).val
      change |t.val-x.val|≤u at ht
      linarith only [ht,he,htri,hn]
    · have hnew : n.sqrt≤j := by
        by_contra! ha
        exact hcd ((hc.bit_eq_of_not_reachable ha hj).trans (hd.bit_eq_of_not_reachable ha hj).symm)
      simpa only [w,dif_neg hj,localizedRadius,if_pos hnew,birthRadius] using chosenWormhole_near t j

theorem localFiber_window_pointwise {f : TowerLimit→ℝ} {g : TowerLimit→ℝ≥0∞}
    (hf : Continuous f) (hg : IsHorizontalUpperControl f g)
    {n : ℕ} {x t : RealPosition} {b c d : BitStream}
    (hc : LocalStream n x 2 b c) (hd : LocalStream n x 2 b d)
    {u : ℝ} (hu : 0≤u) (hn : radius n≤2*u) (ht : dist t x≤u) :
    edist (f (horizontalSheet c t)) (f (horizontalSheet d t))≤
      ∑' j, (streamWindow g (localizedRadius n x u j) t.val (spliceBits c d j)+
        streamWindow g (localizedRadius n x u j) t.val (spliceBits c d (j+1))) := by
  obtain ⟨w,hw,hnear⟩ := exists_local_wormholes hc hd hu hn ht
  refine (splice_horizontalControl_at_wormholes hf hg t c d w hw).trans
    (ENNReal.tsum_le_tsum fun j => ?_)
  by_cases h : c j=d j
  · simp [h]
  · rw [if_neg h]
    exact add_le_add (leg_integral_le_streamWindow g t (w j) _
      (localizedRadius_nonneg n x hu j) (hnear j h))
      (leg_integral_le_streamWindow g t (w j) _
        (localizedRadius_nonneg n x hu j) (hnear j h))

def prefixMeanWindow (g : TowerLimit→ℝ≥0∞) (k : ℕ) (b : BitStream)
    (s x : ℝ) : ℝ≥0∞ :=
  ∫⁻ c, streamWindow g s x c ∂prefixLaw k b

lemma prefixMeanWindow_measurable {g : TowerLimit→ℝ≥0∞} (hg : Measurable g)
    (k : ℕ) (b : BitStream) (s : ℝ) : Measurable (prefixMeanWindow g k b s) :=
  (streamWindow_measurable hg s).lintegral_prod_right'

/-- The local comparison uses two fixed prefixes, with the actual
conditional fair tail laws. -/
theorem localFiber_average_pointwise {f : TowerLimit→ℝ} {g : TowerLimit→ℝ≥0∞}
    (hf : Continuous f) (hg : IsHorizontalUpperControl f g)
    {n : ℕ} {x t : RealPosition} {b c d : BitStream}
    (hc : LocalStream n x 2 b c) (hd : LocalStream n x 2 b d)
    {u : ℝ} (hu : 0≤u) (hn : radius n≤2*u) (ht : dist t x≤u) :
    (∫⁻ z : BitStream×BitStream,
      edist (f (horizontalSheet z.1 t)) (f (horizontalSheet z.2 t))
        ∂((prefixLaw n.sqrt c).prod (prefixLaw n.sqrt d)))≤
      ∑' j, (prefixMeanWindow g n.sqrt (spliceBits c d j) (localizedRadius n x u j) t.val+
        prefixMeanWindow g n.sqrt (spliceBits c d (j+1)) (localizedRadius n x u j) t.val) := by
  let μ := (prefixLaw n.sqrt c).prod (prefixLaw n.sqrt d)
  let s := localizedRadius n x u
  let W (j : ℕ) (z : BitStream×BitStream) :=
    streamWindow g (s j) t.val (splicePair j z)+streamWindow g (s j) t.val (splicePair (j+1) z)
  have hm (j : ℕ) : Measurable (W j) :=
    ((streamWindow_in_stream hg.1 _ _).comp (splicePair_measurable j)).add
      ((streamWindow_in_stream hg.1 _ _).comp (splicePair_measurable (j+1)))
  have hAE : ∀ᵐ z ∂μ, z∈prefixCylinder n.sqrt c ×ˢ prefixCylinder n.sqrt d := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem
      ((prefixCylinder_measurable _ _).prod (prefixCylinder_measurable _ _))).mpr
    filter_upwards [prefixLaw_ae_prefix n.sqrt c] with v hv
    filter_upwards [prefixLaw_ae_prefix n.sqrt d] with w hw
    exact ⟨hv,hw⟩
  have hp : ∀ᵐ z ∂μ, edist (f (horizontalSheet z.1 t)) (f (horizontalSheet z.2 t))≤∑' j,W j z := by
    filter_upwards [hAE] with z hz
    have h1 : LocalStream n x 2 b z.1 := fun j hj =>
      ((mem_prefixCylinder n.sqrt c z.1).mp hz.1 j.val j.isLt).trans (hc j hj)
    have h2 : LocalStream n x 2 b z.2 := fun j hj =>
      ((mem_prefixCylinder n.sqrt d z.2).mp hz.2 j.val j.isLt).trans (hd j hj)
    exact localFiber_window_pointwise hf hg h1 h2 hu hn ht
  refine (lintegral_mono_ae hp).trans ?_
  rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
  apply ENNReal.tsum_le_tsum
  intro j
  unfold W prefixMeanWindow
  have h1 := streamWindow_in_stream hg.1 (s j) t.val
  have h1' : Measurable (fun z : BitStream×BitStream => streamWindow g (s j) t.val (splicePair j z)) :=
    h1.comp (splicePair_measurable j)
  rw [lintegral_add_left h1']
  have he (k : ℕ) :
      (∫⁻ z, streamWindow g (s j) t.val (splicePair k z) ∂μ)=
        ∫⁻ q, streamWindow g (s j) t.val q ∂prefixLaw n.sqrt (spliceBits c d k) := by
    calc
      _ = ∫⁻ q, streamWindow g (s j) t.val q ∂μ.map (splicePair k) :=
        (lintegral_map h1 (splicePair_measurable k)).symm
      _ = _ := by rw [show μ.map (splicePair k)=_ from splicePair_map_prefixLaw n.sqrt k c d]
  rw [he,he]

theorem prefixMeanWindow_integral_le {g : TowerLimit→ℝ≥0∞} (hg : Measurable g)
    (k : ℕ) (b : BitStream) (s a d : ℝ) :
    (∫⁻ x in Icc a d, prefixMeanWindow g k b s x)≤
      ENNReal.ofReal (2*s)*(∫⁻ c, gradientSlab g (a-s) (d+s) c ∂prefixLaw k b) := by
  unfold prefixMeanWindow
  rw [lintegral_lintegral_swap (streamWindow_measurable hg _).aemeasurable,
    ← lintegral_const_mul _ (gradientSlab_measurable hg _ _)]
  apply lintegral_mono
  intro c
  simp_rw [streamWindow,windowKernel_row]
  exact integrate_window_le a d s (clampedGradient_measurable hg c)

#print axioms localFiber_average_pointwise
#print axioms prefixMeanWindow_integral_le

end
end SparseBranching
