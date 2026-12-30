import NT.DynamicalSystems.BasinCrisis.PrecriticalPositiveBasin

namespace BasinCrisis

open Set Filter Function MeasureTheory Real
open scoped Topology ENNReal

noncomputable section

/-- Density points also rule out holes of a fixed relative
length when the holes are merely measurable sets. -/
theorem measure_zero_of_small_measurable_holes (S : Set ℝ) (hS : MeasurableSet S)
    {c : ℝ} (hc : 0<c) (hc₁ : c≤1)
    (hHole : ∀ x∈S, ∀ R>0, ∃ (a b : ℝ) (U : Set ℝ),
      a≤x ∧ x≤b ∧ a<b ∧ b-a≤R ∧ MeasurableSet U ∧ U⊆Icc a b ∧
      ENNReal.ofReal (c*(b-a)) ≤ volume U ∧ Disjoint S U) :
    volume S=0 := by
  by_contra hz
  have hμ : (volume : Measure ℝ).restrict S ≠ 0 := by
    intro h
    have hh := congrArg (fun μ : Measure ℝ => μ univ) h
    change (volume.restrict S) univ=(0 : Measure ℝ) univ at hh
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at hh
    exact hz (by simpa using hh)
  letI : NeBot (ae ((volume : Measure ℝ).restrict S)) := ae_neBot.2 hμ
  obtain ⟨x,hx,hDen⟩ :=
    ((ae_restrict_mem hS).and (Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) S)).exists
  let q := ENNReal.ofReal (1-c/2)
  have hq : q<1 := by
    change ENNReal.ofReal (1-c/2)<1
    rw [←ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
  have hOften := hDen.eventually (lt_mem_nhds hq)
  have hSet : {r : ℝ | q < volume (S ∩ Metric.closedBall x r) / volume (Metric.closedBall x r)}
      ∈ 𝓝[>] (0:ℝ) := hOften
  obtain ⟨R,hR,hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hSet
  obtain ⟨a,b,U,ha,hb,hab,hR',hmU,hU,hMass,hDis⟩ := hHole x hx (R/2) (half_pos hR)
  let r := b-a
  let B := Metric.closedBall x r
  have hr : 0<r := sub_pos.mpr hab
  have hUB : U⊆B := by
    intro y hy
    apply Metric.mem_closedBall.2
    rw [Real.dist_eq]
    have hy' := hU hy
    exact abs_le.mpr ⟨by dsimp [r]; linarith only [hy'.1,hb],
      by dsimp [r]; linarith only [hy'.2,ha]⟩
  have hSum : volume (S∩B)+volume U≤volume B := by
    rw [←measure_union (hDis.mono_left inter_subset_left) hmU]
    exact measure_mono (union_subset inter_subset_right hUB)
  have hBout : volume B=ENNReal.ofReal (2*r) := Real.volume_closedBall x r
  have hBout' : volume B≠∞ := hBout ▸ ENNReal.ofReal_ne_top
  have hFin : volume (S∩B)≠∞ :=
    ne_of_lt ((measure_mono (μ:=(volume : Measure ℝ)) inter_subset_right).trans_lt (lt_top_iff_ne_top.mpr hBout'))
  have hMass' : volume (S∩B)+ENNReal.ofReal (c*r)≤volume B :=
    (add_le_add le_rfl hMass).trans hSum
  have hReal := ENNReal.toReal_mono hBout' hMass'
  rw [ENNReal.toReal_add hFin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity),
    hBout,ENNReal.toReal_ofReal (by positivity)] at hReal
  have hApprox : (volume (S∩B)).toReal≤(1-c/2)*(2*r) := by nlinarith only [hReal]
  have hLe : volume (S∩B)≤q*volume B := by
    rw [hBout,←ENNReal.ofReal_mul (show 0≤1-c/2 by linarith),←ENNReal.ofReal_toReal hFin]
    exact ENNReal.ofReal_le_ofReal hApprox
  have hBpos : volume B≠0 := by rw [hBout]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hRatio : volume (S∩B)/volume B≤q := (ENNReal.div_le_iff hBpos hBout').2 hLe
  have hGt : q<volume (S∩B)/volume B := hδ (show r∈Ioo 0 R from
    ⟨hr,by change r≤R/2 at hR'; linarith⟩)
  exact hGt.not_ge hRatio

set_option maxHeartbeats 1000000 in
/-- Bounded derivative distortion over a full image interval
pulls a measurable fraction back to a comparable source
fraction. The width is arbitrary and no openness is used. -/
theorem pullback_measurable_plaque_fraction (g : ℝ→ℝ) (hg : Differentiable ℝ g)
    (hMono : StrictMono g) {a b t W K c : ℝ} (hab : a<b) (hW : 0<W) (hK : 0<K)
    (hc : 0≤c) (ha : g a=t) (hb : g b=t+W)
    (hDist : ∀ x∈Icc a b, ∀ y∈Icc a b, deriv g x≤K*deriv g y)
    (U : Set ℝ) (hU : MeasurableSet U) (hSub : U⊆Icc t (t+W))
    (hMass : ENNReal.ofReal (c*W)≤volume U) :
    ENNReal.ofReal ((c/K)*(b-a))≤volume (Icc a b ∩ g ⁻¹' U) := by
  let A := Icc a b ∩ g ⁻¹' U
  have hA : MeasurableSet A := measurableSet_Icc.inter (hU.preimage hg.continuous.measurable)
  have hIm : g '' A=U := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨y,hy,rfl⟩
      exact hy.2
    · intro y hy
      have hy' : y∈Icc (g a) (g b) := by rw [ha,hb]; exact hSub hy
      obtain ⟨x,hx,he⟩ := intermediate_value_Icc hab.le hg.continuous.continuousOn hy'
      exact ⟨x,⟨hx,by change g x∈U; rwa [he]⟩,he⟩
  obtain ⟨z,hz,hZ⟩ := exists_deriv_eq_slope g hab hg.continuous.continuousOn hg.differentiableOn
  rw [ha,hb,add_sub_cancel_left] at hZ
  have hPos : 0 < b-a := sub_pos.mpr hab
  let C := K*(W/(b-a))
  have hC : 0<C := mul_pos hK (div_pos hW hPos)
  have hDer (x : ℝ) (hx : x∈A) : deriv g x≤C := by
    have hd := hDist x hx.1 z (Ioo_subset_Icc_self hz)
    rwa [hZ] at hd
  have hIntegral := lintegral_deriv_eq_volume_image_of_monotoneOn hA
    (fun x _ => (hg x).hasDerivAt.hasDerivWithinAt) (hMono.monotone.monotoneOn A)
  rw [hIm] at hIntegral
  have hBound : volume U≤ENNReal.ofReal C*volume A := by
    rw [←hIntegral,←show (∫⁻ _ in A, ENNReal.ofReal C)=ENNReal.ofReal C*volume A by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]]
    exact lintegral_mono_ae ((ae_restrict_mem hA).mono fun {x} hx => ENNReal.ofReal_le_ofReal (hDer x hx))
  have hFin : volume A≠∞ := ne_of_lt ((measure_mono (μ:=(volume : Measure ℝ))
    (show A⊆Icc a b from inter_subset_left)).trans_lt
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin) (hMass.trans hBound)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le,ENNReal.toReal_ofReal (mul_nonneg hc hW.le)] at hReal
  have hIneq : (c/K)*(b-a)≤(volume A).toReal := by
    apply (le_of_mul_le_mul_left _ hC)
    calc
      C*((c/K)*(b-a))=c*W := by dsimp [C]; field_simp [hK.ne',hPos.ne']
      _ ≤ _ := hReal
  rw [←ENNReal.ofReal_toReal hFin]
  exact ENNReal.ofReal_le_ofReal hIneq

set_option maxHeartbeats 1000000 in
/-- A fixed positive fraction of holes on full image windows
forces zero survivor length under expansion and distortion. -/
theorem measure_zero_of_expanding_measurable_image_holes
    (S : Set ℝ) (hS : MeasurableSet S) (g : ℕ→ℝ→ℝ)
    {Λ K W c : ℝ} (hΛ : 1<Λ) (hK : 1≤K) (hW : 0<W) (hc : 0<c) (hc₁ : c≤1)
    (hg : ∀ n, Differentiable ℝ (g n))
    (hExp : ∀ n x, Λ^n≤deriv (g n) x)
    (hDist : ∀ n u v, |g n u-g n v|≤W → deriv (g n) u≤K*deriv (g n) v)
    (N : ℕ) (hImage : ∀ n≥N, ∀ t : ℝ, ∃ U : Set ℝ,
      MeasurableSet U ∧ U⊆Icc t (t+W) ∧ ENNReal.ofReal (c*W)≤volume U ∧
        Disjoint S (g n ⁻¹' U)) :
    volume S=0 := by
  have hΛ₀ := zero_lt_one.trans hΛ
  have hK₀ := zero_lt_one.trans_le hK
  refine measure_zero_of_small_measurable_holes S hS (div_pos hc hK₀)
    ((div_le_one hK₀).mpr (hc₁.trans hK)) ?_
  intro x hx R hR
  have hLim : Tendsto (fun n : ℕ => W*(Λ⁻¹)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr hΛ₀.le) ((inv_lt_one₀ hΛ₀).2 hΛ)).const_mul W)
  obtain ⟨n,hn,hSmall⟩ := ((eventually_ge_atTop N).and (hLim.eventually (gt_mem_nhds hR))).exists
  let f := g n
  have hF : Differentiable ℝ f := hg n
  have hD (s : ℝ) : Λ^n≤deriv f s := hExp n s
  have hD₁ (s : ℝ) : 1≤deriv f s := (one_le_pow₀ hΛ.le).trans (hD s)
  have hSur := surjective_of_uniform_deriv_lower f hF hD₁
  have hMono : StrictMono f := strictMono_of_deriv_pos (fun x => zero_lt_one.trans_le (hD₁ x))
  let t := f x-W/2
  obtain ⟨a,ha⟩ := hSur t
  obtain ⟨b,hb⟩ := hSur (t+W)
  have hax : a<x := hMono.lt_iff_lt.mp (by rw [ha]; dsimp [t]; linarith only [hW])
  have hxb : x<b := hMono.lt_iff_lt.mp (by rw [hb]; dsimp [t]; linarith only [hW])
  have hab : a<b := hax.trans hxb
  have hLen : b-a≤R := by
    have h := mul_sub_le_image_sub_of_le_deriv hF hD hab.le
    rw [hb,ha,add_sub_cancel_left] at h
    have h' : b-a≤W/Λ^n := (le_div_iff₀ (pow_pos hΛ₀ n)).mpr (by rwa [mul_comm])
    rw [div_eq_mul_inv,←inv_pow] at h'
    exact h'.trans hSmall.le
  obtain ⟨U,hU,hSub,hMass,hDis⟩ := hImage n hn t
  let V := Icc a b ∩ f ⁻¹' U
  have hOsc (u : ℝ) (hu : u∈Icc a b) (v : ℝ) (hv : v∈Icc a b) :
      deriv f u≤K*deriv f v := by
    apply hDist n u v
    change |f u-f v|≤W
    have hu₁ := hMono.monotone hu.1
    have hu₂ := hMono.monotone hu.2
    have hv₁ := hMono.monotone hv.1
    have hv₂ := hMono.monotone hv.2
    rw [ha] at hu₁ hv₁
    rw [hb] at hu₂ hv₂
    exact abs_le.mpr ⟨by linarith only [hu₁,hv₂],by linarith only [hu₂,hv₁]⟩
  refine ⟨a,b,V,hax.le,hxb.le,hab,hLen,measurableSet_Icc.inter (hU.preimage hF.continuous.measurable),
    inter_subset_left, pullback_measurable_plaque_fraction f hF hMono hab hW hK₀ hc.le ha hb hOsc U hU hSub hMass,
    hDis.mono_right inter_subset_right⟩

#print axioms measure_zero_of_small_measurable_holes
#print axioms pullback_measurable_plaque_fraction
#print axioms measure_zero_of_expanding_measurable_image_holes

end
end BasinCrisis
