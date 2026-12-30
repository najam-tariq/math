import NT.MetricGeometry.SparseBranches.TangentMeasure

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace SparseBranching
noncomputable section

lemma normalizedBallLaw_recenter_lower (p w : TowerLimit) {r s : ℝ} (hr : 0<r) (hs : 0<s)
    (L : ℕ) (hsub : Metric.ball p r ⊆ Metric.ball w ((2:ℝ)^L*s)) :
    ((128:ℝ≥0∞)^L)⁻¹≤normalizedBallLaw p r (Metric.ball w s) := by
  let a := limitLaw (Metric.ball p r)
  let b := limitLaw (Metric.ball w s)
  let c : ℝ≥0∞ := (128:ℝ≥0∞)^L
  have ha : a≠0 := originalBallMass_ne_zero p hr
  have hat : a≠∞ := measure_ne_top _ _
  have hc : c≠0 := pow_ne_zero _ (by norm_num)
  have hct : c≠∞ := by unfold c; simp
  have hb : a≤c*b := (measure_mono hsub).trans (limitLaw_ball_pow_doubling w hs L)
  have hh : c⁻¹*a≤b :=
    (mul_le_mul_right hb c⁻¹).trans_eq (ENNReal.inv_mul_cancel_left hc hct)
  rw [normalizedBallLaw,Measure.smul_apply,smul_eq_mul]
  calc
    c⁻¹ = a⁻¹*(c⁻¹*a) := by rw [mul_left_comm,ENNReal.inv_mul_cancel ha hat,mul_one]
    _ ≤ a⁻¹*b := mul_le_mul_right hh _

variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem BorelSquareSequence.localPush_eventually_ball_pos {p : TowerLimit} {o : Y}
    (A : BorelSquareSequence Y p o) (y : Y) {ε : ℝ} (hε : 0<ε) :
    ∃ c : ℝ≥0∞, 0<c ∧ ∀ᶠ k in atTop, c≤A.localPush k (Metric.ball y ε) := by
  let D := dist y o
  let s := ε/8
  have hs : 0<s := by dsimp [s]; positivity
  obtain ⟨L,hL⟩ := exists_nat_gt ((D+3)/s)
  have hLs₀ : D+3<(L:ℝ)*s := (div_lt_iff₀ hs).mp hL
  have hLpow : (L:ℝ)≤(2:ℝ)^L := by
    exact_mod_cast (Nat.lt_pow_self (by decide : 1<(2:ℕ)) : L<2^L).le
  have hLs : D+3<(2:ℝ)^L*s := hLs₀.trans_le (mul_le_mul_of_nonneg_right hLpow hs.le)
  obtain ⟨M,hM⟩ := exists_nat_gt (D+s+3)
  let τ (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have ht : Tendsto τ atTop (𝓝 0) := by
    have hnat : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun k : ℕ => le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num))
        tendsto_natCast_atTop_atTop
    simpa [τ,one_div] using hnat.inv_tendsto_atTop
  refine ⟨((128:ℝ≥0∞)^L)⁻¹,ENNReal.inv_pos.mpr (by simp),?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (lt_min zero_lt_one hs)),eventually_ge_atTop M] with k hk hkm
  have hk₀ := hk.trans_le (min_le_left _ _)
  have hks := hk.trans_le (min_le_right _ _)
  have hkm' : (M:ℝ)≤(k:ℝ) := by exact_mod_cast hkm
  let r := radius ((A.subseq k)^2)
  have hr : 0<r := radius_pos _
  let B := Metric.ball p (((k+1+1:ℕ):ℝ)*r)
  have hpB : p∈B := Metric.mem_ball_self (mul_pos (Nat.cast_pos.mpr (by omega)) hr)
  have hy : y∈Metric.ball o ((k+1:ℕ):ℝ) := by
    change D<_
    push_cast
    linarith only [hM,hkm',hs]
  obtain ⟨w,hw,hwy⟩ := A.covers k y hy
  have hw' : w∈B := hw
  have hwp : scaledDist (A.subseq k) w p<D+2*τ k := by
    have hdist := (abs_le.mp (A.distortion k w hw' p hpB)).1
    rw [A.atBase k] at hdist
    have htri := dist_triangle (A.maps k w) y o
    rw [dist_comm (A.maps k w) y] at htri
    change dist (A.maps k w) o ≤ dist y (A.maps k w)+D at htri
    linarith only [htri,hdist,hwy]
  have hsub : Metric.ball p r ⊆ Metric.ball w ((2:ℝ)^L*(s*r)) := by
    intro x hx
    have hxp : scaledDist (A.subseq k) x p<1 :=
      (div_lt_iff₀ hr).mpr (by simpa only [one_mul] using hx)
    have htri := scaledDist_triangle (A.subseq k) x p w
    rw [scaledDist_comm (A.subseq k) p w] at htri
    change dist x w < _
    rw [← mul_assoc]
    apply (div_lt_iff₀ hr).mp
    change scaledDist (A.subseq k) x w < _
    linarith only [hxp,htri,hwp,hk₀,hLs]
  have hm := normalizedBallLaw_recenter_lower p w hr (mul_pos hs hr) L hsub
  apply hm.trans
  rw [BorelSquareSequence.localPush,Measure.map_apply (A.measurableMaps k)
    Metric.isOpen_ball.measurableSet,
    Measure.restrict_apply (Metric.isOpen_ball.measurableSet.preimage (A.measurableMaps k))]
  apply measure_mono
  intro x hx
  have hxw : scaledDist (A.subseq k) x w<s := (div_lt_iff₀ hr).mpr hx
  have hxp : x∈B := by
    have htri := scaledDist_triangle (A.subseq k) x w p
    change dist x p < _
    apply (div_lt_iff₀ hr).mp
    change scaledDist (A.subseq k) x p < _
    push_cast
    linarith only [htri,hxw,hwp,hk₀,hM,hkm']
  refine ⟨?_,hxp⟩
  have hd := (abs_le.mp (A.distortion k x hxp w hw')).2
  have htri := dist_triangle (A.maps k x) (A.maps k w) y
  rw [dist_comm (A.maps k w) y] at htri
  change dist (A.maps k x) y<ε
  dsimp only [s] at hxw hks
  linarith only [htri,hd,hwy,hxw,hks,hε]

def ballBump (y : Y) (ε : ℝ) : Y →ᵇ ℝ≥0 :=
  (radialCutoff (0:ℝ) 1).compContinuous
    ⟨fun x => 2*dist x y/ε,
      (continuous_const.mul (continuous_id.dist continuous_const)).div_const ε⟩

lemma ballBump_one (y : Y) {ε : ℝ} (hε : 0<ε) {x : Y}
    (hx : x∈Metric.ball y (ε/2)) : ballBump y ε x=1 := by
  change radialCutoff (0:ℝ) 1 (2*dist x y/ε)=1
  apply radialCutoff_one_on_ball
  have hx' : dist x y<ε/2 := hx
  rw [Metric.mem_closedBall]
  norm_num only [Nat.cast_one]
  change dist (2*dist x y/ε:ℝ) 0≤(1:ℝ)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hε).mpr
  linarith only [hx']

omit [MeasurableSpace Y] [BorelSpace Y] in
lemma ballBump_zero (y : Y) {ε : ℝ} (hε : 0<ε) {x : Y}
    (hx : x∉Metric.ball y ε) : ballBump y ε x=0 := by
  change radialCutoff (0:ℝ) 1 (2*dist x y/ε)=0
  apply radialCutoff_zero_outside
  have hx' : ε≤dist x y := le_of_not_gt hx
  change ¬ dist (2*dist x y/ε:ℝ) 0<(↑(1:ℕ):ℝ)+1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply not_lt_of_ge
  apply (le_div_iff₀ hε).mpr
  norm_num
  linarith only [hx']

lemma ballBump_compactSupport [ProperSpace Y] (y : Y) {ε : ℝ} (hε : 0<ε) :
    HasCompactSupport (ballBump y ε) := by
  apply (isCompact_closedBall y ε).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hn
  have he := ballBump_zero y hε (fun hh => hn (Metric.ball_subset_closedBall hh))
  exact hx he

theorem BorelSquareSequence.vague_limit_ball_pos [ProperSpace Y]
    {p : TowerLimit} {o : Y} (A : BorelSquareSequence Y p o) {m : ℕ→ℕ}
    (hm : StrictMono m) {ξ : Measure Y}
    (h : ∀ (f : Y →ᵇ ℝ≥0), HasCompactSupport f →
      Tendsto (fun k => ∫⁻ x, (f x:ℝ≥0∞) ∂(A.localPush (m k))) atTop
        (𝓝 (∫⁻ x, (f x:ℝ≥0∞) ∂ξ))) (y : Y) {ε : ℝ} (hε : 0<ε) :
    0<ξ (Metric.ball y ε) := by
  let f := ballBump y ε
  let B := Metric.ball y (ε/2)
  have h₁ : ∀ x, B.indicator (fun _ => (1:ℝ≥0∞)) x≤(f x:ℝ≥0∞) := by
    intro x
    by_cases hx : x∈B
    · rw [indicator_of_mem hx,show f x=1 from ballBump_one y hε hx,ENNReal.coe_one]
    · rw [indicator_of_notMem hx]
      exact bot_le
  have h₂ : ∀ x, (f x:ℝ≥0∞)≤(Metric.ball y ε).indicator (fun _ => (1:ℝ≥0∞)) x := by
    intro x
    by_cases hx : x∈Metric.ball y ε
    · rw [indicator_of_mem hx]
      exact ENNReal.coe_le_coe.mpr (radialCutoff_le_one _ _ _)
    · rw [indicator_of_notMem hx,show f x=0 from ballBump_zero y hε hx,ENNReal.coe_zero]
  obtain ⟨c,hc,hlo⟩ := A.localPush_eventually_ball_pos y (ε:=ε/2) (by positivity)
  have hlo' : ∀ᶠ k in atTop, c≤∫⁻ x, (f x:ℝ≥0∞) ∂(A.localPush (m k)) := by
    filter_upwards [hm.tendsto_atTop.eventually hlo] with k hk
    refine hk.trans ?_
    rw [← lintegral_indicator_one Metric.isOpen_ball.measurableSet]
    exact lintegral_mono h₁
  have hξ : c≤∫⁻ x, (f x:ℝ≥0∞) ∂ξ := ge_of_tendsto (h f (ballBump_compactSupport y hε)) hlo'
  refine hc.trans_le (hξ.trans ?_)
  rw [← lintegral_indicator_one Metric.isOpen_ball.measurableSet]
  exact lintegral_mono h₂

/-- At each point the square blowups have a non-normed proper
pointed model with a full-support locally finite limit of the
normalized measures, tested on continuous compactly supported functions. -/
theorem exists_measured_non_normed_square_limit (p : TowerLimit) :
    ∃ Y : Type, ∃ d : MetricSpace Y, letI := d; letI : MeasurableSpace Y := borel Y
      ∃ o : Y, ProperSpace Y ∧ ∃ A : BorelSquareSequence Y p o,
        ∃ (m : ℕ→ℕ) (ξ : Measure Y), StrictMono m ∧ IsLocallyFiniteMeasure ξ ∧
          (∀ y : Y, ∀ r : ℝ, 0<r → 0<ξ (Metric.ball y r)) ∧
          (∀ (f : Y →ᵇ ℝ≥0), HasCompactSupport f →
            Tendsto (fun k => ∫⁻ x, (f x:ℝ≥0∞) ∂(A.localPush (m k))) atTop
              (𝓝 (∫⁻ x, (f x:ℝ≥0∞) ∂ξ))) ∧
          ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
            IsEmpty (Y ≃ᵢ E) := by
  obtain ⟨Y,d,h⟩ := exists_non_normed_borel_square_sequence p
  letI := d
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  obtain ⟨o,hp,⟨A⟩,hn⟩ := h
  letI : ProperSpace Y := hp
  obtain ⟨m,ξ,hm,hξ,hv⟩ := A.vague_subsequence
  exact ⟨Y,d,o,hp,A,m,ξ,hm,hξ,fun y _ hr => A.vague_limit_ball_pos hm hv y hr,hv,hn⟩

#print axioms BorelSquareSequence.localPush_eventually_ball_pos
#print axioms exists_measured_non_normed_square_limit

end
end SparseBranching
