import NT.MetricGeometry.SparseBranches.BitwiseGradient

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace SparseBranching
noncomputable section

def windowKernel (s : ℝ) (f : ℝ → ℝ≥0∞) (x t : ℝ) : ℝ≥0∞ :=
  if |x-t|≤s then f t else 0

lemma windowKernel_measurable (s : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Function.uncurry (windowKernel s f)) := by
  have hm : Measurable (fun z : ℝ×ℝ => z.1-z.2) := measurable_fst.sub measurable_snd
  have hc : MeasurableSet {z : ℝ×ℝ | |z.1-z.2|≤s} :=
    measurableSet_le (continuous_abs.measurable.comp hm) measurable_const
  exact (hf.comp measurable_snd).ite hc measurable_const

lemma windowKernel_row (s : ℝ) (f : ℝ → ℝ≥0∞) (x : ℝ) :
    (∫⁻ t, windowKernel s f x t) = ∫⁻ t in Icc (x-s) (x+s), f t := by
  rw [← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro t
  have hi : |x-t|≤s ↔ t∈Icc (x-s) (x+s) := by
    rw [abs_le]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith only [h₁,h₂],by linarith only [h₁,h₂]⟩
  by_cases ht : t∈Icc (x-s) (x+s)
  · simp [windowKernel,hi.mpr ht,ht]
  · simp [windowKernel,mt hi.mp ht,ht]

lemma windowKernel_column (a b s : ℝ) (f : ℝ → ℝ≥0∞) (t : ℝ) :
    (∫⁻ x in Icc a b, windowKernel s f x t)≤
      (Icc (a-s) (b+s)).indicator (fun t => ENNReal.ofReal (2*s)*f t) t := by
  by_cases ht : t∈Icc (a-s) (b+s)
  · rw [indicator_of_mem ht]
    have he : (fun x => windowKernel s f x t)=(Icc (t-s) (t+s)).indicator (fun _ => f t) := by
      funext x
      have hi : |x-t|≤s ↔ x∈Icc (t-s) (t+s) := by
        rw [abs_le]
        constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith only [h₁,h₂],by linarith only [h₁,h₂]⟩
      by_cases hx : x∈Icc (t-s) (t+s)
      · simp [windowKernel,hi.mpr hx,hx]
      · simp [windowKernel,mt hi.mp hx,hx]
    rw [he,lintegral_indicator measurableSet_Icc,setLIntegral_const]
    have hm : (volume.restrict (Icc a b)) (Icc (t-s) (t+s))≤
        (volume : Measure ℝ) (Icc (t-s) (t+s)) := Measure.restrict_le_self _
    refine (mul_le_mul_right hm _).trans_eq ?_
    rw [Real.volume_Icc,show t+s-(t-s)=2*s by ring,mul_comm]
  · rw [indicator_of_notMem ht]
    have he : (∫⁻ x in Icc a b, windowKernel s f x t)=∫⁻ _ in Icc a b, (0:ℝ≥0∞) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro x hx
      have hn : ¬|x-t|≤s := by
        intro h
        have h' := abs_le.mp h
        apply ht
        exact ⟨by linarith only [hx.1,h'.2],by linarith only [hx.2,h'.1]⟩
      simp [windowKernel,hn]
    rw [he,lintegral_zero]

/-- The exact one-dimensional congestion estimate: a window of
radius s visits each location for length at most 2s, and can visit
only the expanded interval. -/
theorem integrate_window_le (a b s : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in Icc a b, ∫⁻ t in Icc (x-s) (x+s), f t)≤
      ENNReal.ofReal (2*s)*(∫⁻ t in Icc (a-s) (b+s), f t) := by
  simp_rw [← windowKernel_row s f]
  rw [lintegral_lintegral_swap (windowKernel_measurable s hf).aemeasurable]
  have h := lintegral_mono (μ:=(volume : Measure ℝ)) (windowKernel_column a b s f)
  rw [lintegral_indicator measurableSet_Icc,lintegral_const_mul _ hf] at h
  exact h

def clampedGradient (g : TowerLimit→ℝ≥0∞) (b : BitStream) : ℝ→ℝ≥0∞ :=
  (Icc (0:ℝ) 1).indicator (g ∘ horizontalCurve b)

lemma clampedGradient_measurable {g : TowerLimit→ℝ≥0∞} (hg : Measurable g) (b : BitStream) :
    Measurable (clampedGradient g b) :=
  (hg.comp (horizontalCurve_continuous b).measurable).indicator measurableSet_Icc

theorem bitLegCost_le_window (g : TowerLimit→ℝ≥0∞) (x : RealPosition) (j : ℕ) (b : BitStream) :
    bitLegCost g x j b ≤
      ∫⁻ t in Icc (x.val-radius (birthLevel j)) (x.val+radius (birthLevel j)), clampedGradient g b t := by
  unfold bitLegCost
  have h1 : (∫⁻ t in uIcc x.val (chosenWormhole x j).val, g (horizontalCurve b t)) =
      ∫⁻ t in uIcc x.val (chosenWormhole x j).val, clampedGradient g b t := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    have ht' : t∈Icc (0:ℝ) 1 :=
      uIcc_subset_Icc x.property (chosenWormhole x j).property ht
    change g (horizontalCurve b t)=(Icc (0:ℝ) 1).indicator (g ∘ horizontalCurve b) t
    rw [indicator_of_mem ht']
    rfl
  rw [h1]
  apply lintegral_mono_set
  apply uIcc_subset_Icc
  · have hr := radius_pos (birthLevel j)
    exact ⟨by linarith only [hr],by linarith only [hr]⟩
  · have h := abs_le.mp (chosenWormhole_near x j)
    exact ⟨by linarith only [h.2],by linarith only [h.1]⟩

lemma oneBit_window_pointwise {f : TowerLimit→ℝ} {g : TowerLimit→ℝ≥0∞}
    (hg : IsArcUpperGradient f g) (b : BitStream) (j : ℕ) (c : Bool) (x : RealPosition) :
    let s := radius (birthLevel j)
    edist (f (horizontalSheet b x)) (f (horizontalSheet (Function.update b j c) x))≤
      (∫⁻ t in Icc (x.val-s) (x.val+s), clampedGradient g b t)+
      (∫⁻ t in Icc (x.val-s) (x.val+s), clampedGradient g (Function.update b j c) t) := by
  have h := switch_upperGradient hg b j c x (chosenWormhole x j) (chosenWormhole_mem x j)
  exact h.trans (add_le_add (bitLegCost_le_window g x j b)
    (bitLegCost_le_window g x j (Function.update b j c)))

theorem windowIntegral_measurable (s : ℝ) {f : ℝ→ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x => ∫⁻ t in Icc (x-s) (x+s), f t) := by
  simp_rw [← windowKernel_row s f]
  exact Measurable.lintegral_prod_right' (windowKernel_measurable s hf)

/-- Averaging the transport inequality over the base interval
pays each leg only to the extent of a radius-s window. The fields
are extended by zero outside the physical unit interval. -/
theorem oneBit_integrated_transport {f : TowerLimit→ℝ} {g : TowerLimit→ℝ≥0∞}
    (hg : IsArcUpperGradient f g) (b : BitStream) (j : ℕ) (c : Bool)
    {a d : ℝ} (ha : 0≤a) (hd : d≤1) :
    let s := radius (birthLevel j)
    (∫⁻ x in Icc a d, edist (f (horizontalCurve b x))
      (f (horizontalCurve (Function.update b j c) x))) ≤
       ENNReal.ofReal (2*s)*
         ((∫⁻ t in Icc (a-s) (d+s), clampedGradient g b t) +
         ∫⁻ t in Icc (a-s) (d+s), clampedGradient g (Function.update b j c) t) := by
  let s := radius (birthLevel j)
  let u (x : ℝ) := ∫⁻ t in Icc (x-s) (x+s), clampedGradient g b t
  let v (x : ℝ) := ∫⁻ t in Icc (x-s) (x+s), clampedGradient g (Function.update b j c) t
  have hl : (∫⁻ x in Icc a d, edist (f (horizontalCurve b x))
      (f (horizontalCurve (Function.update b j c) x))) ≤ ∫⁻ x in Icc a d, u x+v x := by
    apply setLIntegral_mono' measurableSet_Icc
    intro x hx
    have hx' : x∈Icc (0:ℝ) 1 := ⟨ha.trans hx.1,hx.2.trans hd⟩
    let y : RealPosition := ⟨x,hx'⟩
    have he := oneBit_window_pointwise hg b j c y
    change edist (f (horizontalCurve b y.val))
      (f (horizontalCurve (Function.update b j c) y.val))≤u y.val+v y.val
    rw [horizontalCurve_at b y,horizontalCurve_at (Function.update b j c) y]
    exact he
  apply hl.trans
  change (∫⁻ x in Icc a d, u x+v x)≤ENNReal.ofReal (2*s) * _
  have hu : Measurable u := windowIntegral_measurable s (clampedGradient_measurable hg.1 b)
  rw [lintegral_add_left hu,mul_add]
  exact add_le_add (integrate_window_le a d s (clampedGradient_measurable hg.1 b))
    (integrate_window_le a d s (clampedGradient_measurable hg.1 (Function.update b j c)))

#print axioms integrate_window_le
#print axioms oneBit_integrated_transport

end
end SparseBranching
