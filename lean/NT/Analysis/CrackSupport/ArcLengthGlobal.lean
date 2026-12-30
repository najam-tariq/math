import NT.Analysis.CrackSupport.ArcLength

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff Function

namespace MumfordShah
noncomputable section

private def curveRatio (e : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1+e)/(1-e))

private theorem Arc.local_length_compare (γ : Arc) {a b ε : ℝ} {P : Set ℝ} {v : Plane}
    (hP : MeasurableSet P) (hPI : P ⊆ Ioo a b) (hI : Ioo a b ⊆ Ioo 0 1)
    (hv : v ≠ 0) (hε : 0 < ε) (hε₁ : ε < 1)
    (hvel : ∀ t ∈ Ioo a b, ‖deriv γ.map t - v‖ ≤ ε*‖v‖) :
    μH[1] (γ.map '' P) ≤ curveRatio ε * (∫⁻ t in P, γ.speed t) ∧
    (∫⁻ t in P, γ.speed t) ≤ curveRatio ε * μH[1] (γ.map '' P) := by
  obtain ⟨hHl,hHu,hIl,hIu⟩ := γ.local_length_sandwich hP hPI hI hv hε hε₁ hvel
  let low := ENNReal.ofReal ((1-ε)*‖v‖) * volume P
  let high := ENNReal.ofReal ((1+ε)*‖v‖) * volume P
  have hR : high = curveRatio ε * low := by
    have hden : 0 < 1-ε := sub_pos.mpr hε₁
    have hR₀ : 0 ≤ (1+ε)/(1-ε) := div_nonneg (by linarith) hden.le
    dsimp only [high,curveRatio,low]
    rw [←mul_assoc,←ENNReal.ofReal_mul hR₀]
    congr 2
    field_simp
  constructor
  · refine hHu.trans (show high ≤ curveRatio ε * (∫⁻ t in P, γ.speed t) from ?_)
    rw [hR]
    exact mul_le_mul_right hIl _
  · refine hIu.trans (show high ≤ curveRatio ε * μH[1] (γ.map '' P) from ?_)
    rw [hR]
    exact mul_le_mul_right hHl _

private theorem Arc.has_small_velocity_variation (γ : Arc) {ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ q r : ℚ, x ∈ Ioo (q : ℝ) r ∧ (Ioo (q : ℝ) r ⊆ Ioo 0 1) ∧
      ∃ v : Plane, v ≠ 0 ∧ ∀ t ∈ Ioo (q : ℝ) r, ‖deriv γ.map t - v‖ ≤ ε*‖v‖ := by
  let v := deriv γ.map x
  have hv : v ≠ 0 := γ.regularInterior x hx
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hD : ∀ᶠ y in 𝓝 x, y ∈ Ioo (0:ℝ) 1 := isOpen_Ioo.mem_nhds hx
  have hc := (γ.smoothInterior.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl x hx).continuousAt hD
  have hn : ContinuousAt (fun t => ‖deriv γ.map t - v‖) x := (hc.sub continuousAt_const).norm
  have hE : ∀ᶠ t in 𝓝 x, ‖deriv γ.map t - v‖ < ε*‖v‖ :=
    hn.tendsto.eventually (Iio_mem_nhds (by simpa only [v,sub_self,norm_zero] using mul_pos hε hvn))
  obtain ⟨l,u,⟨hl,hu⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hD.and hE)
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn hl
  obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn hu
  have hs : Ioo (q : ℝ) r ⊆ Ioo l u := Ioo_subset_Ioo hq₁.le hr₂.le
  exact ⟨q,r,⟨hq₂,hr₁⟩,fun t ht => (h (hs ht)).1,v,hv,fun t ht => (h (hs ht)).2.le⟩

private theorem Arc.velocity_patch_partition (γ : Arc) {S : Set ℝ} (hS : MeasurableSet S)
    (hSI : S ⊆ Ioo 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℕ → Set ℝ, (⋃ j, P j) = S ∧ (∀ j, MeasurableSet (P j)) ∧ Pairwise (Disjoint on P) ∧
      ∀ j, P j = ∅ ∨ ∃ a b : ℝ, P j ⊆ Ioo a b ∧ Ioo a b ⊆ Ioo 0 1 ∧
        ∃ v : Plane, v ≠ 0 ∧ ∀ t ∈ Ioo a b, ‖deriv γ.map t - v‖ ≤ ε*‖v‖ := by
  classical
  obtain ⟨E,hE⟩ := (Set.to_countable (univ : Set (ℚ × ℚ))).exists_eq_range Set.univ_nonempty
  let lo (j : ℕ) : ℝ := (E j).1
  let hi (j : ℕ) : ℝ := (E j).2
  let K (j : ℕ) := Ioo (lo j) (hi j)
  let Good (T : Set ℝ) := T ⊆ Ioo 0 1 ∧
    ∃ v : Plane, v ≠ 0 ∧ ∀ t ∈ T, ‖deriv γ.map t - v‖ ≤ ε*‖v‖
  let Q (j : ℕ) := if Good (K j) then S ∩ K j else ∅
  have hM (j : ℕ) : MeasurableSet (Q j) := by
    unfold Q
    split
    · exact hS.inter measurableSet_Ioo
    · exact MeasurableSet.empty
  have hU : (⋃ j, Q j) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      unfold Q at hj
      split at hj
      · exact hj.1
      · exact (notMem_empty x hj).elim
    · intro hx
      obtain ⟨q,r,hqr,hsub,v,hv,hv'⟩ := γ.has_small_velocity_variation hε (hSI hx)
      have he : (q,r) ∈ range E := hE ▸ mem_univ _
      obtain ⟨j,hj⟩ := he
      have hK : K j = Ioo (q : ℝ) r := by simp [K,lo,hi,hj]
      apply mem_iUnion.mpr
      refine ⟨j,?_⟩
      change x ∈ if Good (K j) then S ∩ K j else ∅
      rw [hK, if_pos (show Good (Ioo (q : ℝ) r) from ⟨hsub,v,hv,hv'⟩)]
      exact ⟨hx,hqr⟩
  refine ⟨disjointed Q, (iUnion_disjointed (f := Q)).trans hU,
    MeasurableSet.disjointed hM, disjoint_disjointed Q, ?_⟩
  intro j
  have h := disjointed_subset Q j
  unfold Q at h
  split at h
  · rename_i hG
    exact Or.inr ⟨lo j,hi j,h.trans inter_subset_right,hG.1,hG.2⟩
  · exact Or.inl (subset_empty_iff.mp h)

private theorem Arc.measure_and_speed_compare (γ : Arc) {S : Set ℝ} (hS : MeasurableSet S)
    (hSI : S ⊆ Ioo 0 1) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    μH[1] (γ.map '' S) ≤ curveRatio ε * (∫⁻ t in S, γ.speed t) ∧
    (∫⁻ t in S, γ.speed t) ≤ curveRatio ε * μH[1] (γ.map '' S) := by
  obtain ⟨P,hU,hM,hdis,hP⟩ := γ.velocity_patch_partition hS hSI hε
  have hPI (j : ℕ) : P j ⊆ Icc 0 1 := by
    intro x hx
    apply Ioo_subset_Icc_self
    apply hSI
    rw [←hU]
    exact mem_iUnion.mpr ⟨j,hx⟩
  have hImm (j : ℕ) : MeasurableSet (γ.map '' P j) :=
    (hM j).image_of_continuousOn_injOn (γ.continuous.mono (hPI j)) (γ.injective.mono (hPI j))
  have hI (j : ℕ) (k : ℕ) (hjk : j ≠ k) : Disjoint (γ.map '' P j) (γ.map '' P k) := by
    refine Set.disjoint_left.mpr ?_
    intro z
    rintro ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hxy := γ.injective (hPI k hy) (hPI j hx) he
    subst y
    exact Set.disjoint_left.mp (hdis hjk) hx hy
  have hC (j : ℕ) :
      μH[1] (γ.map '' P j) ≤ curveRatio ε * (∫⁻ t in P j, γ.speed t) ∧
      (∫⁻ t in P j, γ.speed t) ≤ curveRatio ε * μH[1] (γ.map '' P j) := by
    rcases hP j with hp|⟨a,b,hsp,hsI,v,hv,hvel⟩
    · simp [hp]
    · exact γ.local_length_compare (hM j) hsp hsI hv hε hε₁ hvel
  have hm : μH[1] (γ.map '' S) = ∑' j, μH[1] (γ.map '' P j) := by
    rw [←hU,image_iUnion,measure_iUnion (fun a b h => hI a b h) hImm]
  have hi : (∫⁻ t in S, γ.speed t) = ∑' j, ∫⁻ t in P j, γ.speed t := by
    rw [←hU,lintegral_iUnion hM hdis]
  constructor
  · rw [hm,hi,←ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun j => (hC j).1
  · rw [hm,hi,←ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun j => (hC j).2

/-- Exact Euclidean Hausdorff length on every measurable restriction of the
actual regular arc. No bound on the speed towards its endpoints is needed. -/
theorem Arc.hausdorff_length (γ : Arc) {S : Set ℝ} (hS : MeasurableSet S)
    (hSI : S ⊆ Ioo 0 1) : μH[1] (γ.map '' S) = ∫⁻ t in S, γ.speed t := by
  have hR : Tendsto curveRatio (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc₀ : ContinuousAt (fun ε : ℝ => (1+ε)/(1-ε)) 0 :=
      (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) (by norm_num)
    have hc : ContinuousAt curveRatio 0 := ENNReal.continuous_ofReal.continuousAt.comp hc₀
    simpa [curveRatio] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hE : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo (0 : ℝ) 1 := by
    have h : ∀ᶠ e : ℝ in 𝓝 0, e < 1 := Iio_mem_nhds (by norm_num)
    filter_upwards [eventually_mem_nhdsWithin, h.filter_mono (f₁ := 𝓝[>] 0) nhdsWithin_le_nhds] with e h₁ h₂
    exact ⟨h₁,h₂⟩
  apply le_antisymm
  · apply ge_of_tendsto (f := fun e => curveRatio e * ∫⁻ t in S, γ.speed t) ?_
      (hE.mono fun e he => (γ.measure_and_speed_compare hS hSI he.1 he.2).1)
    simpa only [one_mul] using ENNReal.Tendsto.mul_const hR (Or.inl one_ne_zero)
  · apply ge_of_tendsto (f := fun e => curveRatio e * μH[1] (γ.map '' S)) ?_
      (hE.mono fun e he => (γ.measure_and_speed_compare hS hSI he.1 he.2).2)
    simpa only [one_mul] using ENNReal.Tendsto.mul_const hR (Or.inl one_ne_zero)

#print axioms Arc.hausdorff_length

end
end MumfordShah
