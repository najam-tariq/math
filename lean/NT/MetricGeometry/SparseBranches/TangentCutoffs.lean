import NT.MetricGeometry.SparseBranches.PointedBorelApproximation
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace SparseBranching
noncomputable section

variable {Y : Type} [MetricSpace Y]

def radialCutoff (o : Y) (R : ℕ) : Y →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (min 1 ((R:ℝ)+1-dist x o)).toNNReal,
      continuous_real_toNNReal.comp (continuous_const.min
        (continuous_const.sub (continuous_id.dist continuous_const)))⟩ 1 (by
    intro x y
    have hx : (min 1 ((R:ℝ)+1-dist x o)).toNNReal≤1 :=
      Real.toNNReal_le_iff_le_coe.mpr (min_le_left _ _)
    have hy : (min 1 ((R:ℝ)+1-dist y o)).toNNReal≤1 :=
      Real.toNNReal_le_iff_le_coe.mpr (min_le_left _ _)
    change |((min 1 ((R:ℝ)+1-dist x o)).toNNReal:ℝ)-
      ((min 1 ((R:ℝ)+1-dist y o)).toNNReal:ℝ)|≤1
    exact abs_sub_le_iff.mpr ⟨
      sub_le_iff_le_add.mpr ((show _≤(1:ℝ) by exact_mod_cast hx).trans (le_add_of_nonneg_right (by positivity))),
      sub_le_iff_le_add.mpr ((show _≤(1:ℝ) by exact_mod_cast hy).trans (le_add_of_nonneg_right (by positivity)))⟩)

lemma radialCutoff_le_one (o : Y) (R : ℕ) (x : Y) : radialCutoff o R x≤1 :=
  Real.toNNReal_le_iff_le_coe.mpr (min_le_left _ _)

lemma radialCutoff_one_on_ball (o : Y) (R : ℕ) {x : Y} (hx : x∈Metric.closedBall o (R:ℝ)) :
    radialCutoff o R x=1 := by
  change (min 1 ((R:ℝ)+1-dist x o)).toNNReal=1
  have hx' : dist x o≤(R:ℝ) := hx
  rw [min_eq_left (by linarith only [hx']),Real.toNNReal_one]

lemma radialCutoff_zero_outside (o : Y) (R : ℕ) {x : Y}
    (hx : x∉Metric.ball o ((R:ℝ)+1)) : radialCutoff o R x=0 := by
  have hx' : (R:ℝ)+1≤dist x o := le_of_not_gt hx
  change (min 1 ((R:ℝ)+1-dist x o)).toNNReal=0
  rw [Real.toNNReal_eq_zero]
  exact (min_le_right _ _).trans (by linarith only [hx'])

lemma radialCutoff_absorb (o : Y) (R S : ℕ) (h : R<S) (x : Y) :
    radialCutoff o S x * radialCutoff o R x=radialCutoff o R x := by
  by_cases hx : x∈Metric.ball o ((R:ℝ)+1)
  · have hx' : dist x o<(R:ℝ)+1 := hx
    have hRS : (R:ℝ)+1≤(S:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
    rw [radialCutoff_one_on_ball o S (hx'.le.trans hRS),one_mul]
  · rw [radialCutoff_zero_outside o R hx,mul_zero]

section Measure
variable [MeasurableSpace Y] [BorelSpace Y]

def cutoffMeasure (o : Y) (R : ℕ) (μ : Measure Y) : Measure Y :=
  μ.withDensity fun x => (radialCutoff o R x:ℝ≥0∞)

theorem cutoffMeasure_measurable_weight (o : Y) (R : ℕ) :
    Measurable (fun x => (radialCutoff o R x:ℝ≥0∞)) :=
  measurable_coe_nnreal_ennreal.comp (radialCutoff o R).continuous.measurable

omit [BorelSpace Y] in
theorem cutoffMeasure_le (o : Y) (R : ℕ) (μ : Measure Y) : cutoffMeasure o R μ≤μ := by
  have hw : cutoffMeasure o R μ≤μ.withDensity (fun _ : Y => (1:ℝ≥0∞)) :=
    withDensity_mono (ae_of_all _ fun x => ENNReal.coe_le_coe.mpr (radialCutoff_le_one o R x))
  exact hw.trans_eq (withDensity_one (μ:=μ))

instance cutoffMeasure_finite (o : Y) (R : ℕ) (μ : Measure Y) [IsFiniteMeasure μ] :
    IsFiniteMeasure (cutoffMeasure o R μ) := isFiniteMeasure_of_le _ (cutoffMeasure_le o R μ)

def finiteCutoff (o : Y) (R : ℕ) (μ : FiniteMeasure Y) : FiniteMeasure Y :=
  ⟨cutoffMeasure o R μ,inferInstance⟩

theorem finiteCutoff_continuous (o : Y) (R : ℕ) :
    Continuous (finiteCutoff o R) := by
  rw [continuous_iff_continuousAt]
  intro μ
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro g
  let f := radialCutoff o R
  have he (ν : FiniteMeasure Y) :
      (∫⁻ x, (g x:ℝ≥0∞) ∂((finiteCutoff o R ν : FiniteMeasure Y) : Measure Y))=
        ∫⁻ x, ((f*g) x:ℝ≥0∞) ∂(ν : Measure Y) := by
    change (∫⁻ x, (g x:ℝ≥0∞) ∂cutoffMeasure o R ν)=_
    unfold cutoffMeasure
    have hgm : Measurable (fun x : Y => (g x:ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp g.continuous.measurable
    calc
      _ = ∫⁻ x, (radialCutoff o R x:ℝ≥0∞)*(g x:ℝ≥0∞) ∂(ν : Measure Y) :=
        lintegral_withDensity_eq_lintegral_mul _ (cutoffMeasure_measurable_weight o R) hgm
      _ = _ := by simp [f]
  simp only [he]
  exact FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp
    (tendsto_id : Tendsto id (𝓝 μ) (𝓝 μ)) (f*g)

theorem cutoffMeasure_absorb (o : Y) (R S : ℕ) (h : R<S) (μ : Measure Y) :
    cutoffMeasure o R (cutoffMeasure o S μ)=cutoffMeasure o R μ := by
  unfold cutoffMeasure
  rw [← withDensity_mul _ (cutoffMeasure_measurable_weight o S)
    (cutoffMeasure_measurable_weight o R)]
  congr 1
  funext x
  simp only [Pi.mul_apply,← ENNReal.coe_mul,radialCutoff_absorb o R S h]

theorem cutoffMeasure_closedBall (o : Y) (R : ℕ) (μ : Measure Y) :
    (cutoffMeasure o R μ).restrict (Metric.closedBall o (R:ℝ))=
      μ.restrict (Metric.closedBall o (R:ℝ)) := by
  unfold cutoffMeasure
  rw [restrict_withDensity Metric.isClosed_closedBall.measurableSet]
  let N := μ.restrict (Metric.closedBall o (R:ℝ))
  have he : (fun x => (radialCutoff o R x:ℝ≥0∞)) =ᵐ[N] fun _ => 1 := by
    apply (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mpr
    exact ae_of_all _ fun x hx => by
      simp only [radialCutoff_one_on_ball o R hx,ENNReal.coe_one]
  exact (withDensity_congr_ae he).trans (withDensity_one (μ:=N))

theorem cutoffMeasure_compl_closedBall_zero (o : Y) (R : ℕ) (μ : Measure Y) :
    cutoffMeasure o R μ (Metric.closedBall o ((R:ℝ)+1))ᶜ=0 := by
  rw [cutoffMeasure,withDensity_apply _ Metric.isClosed_closedBall.measurableSet.compl]
  refine (setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet.compl
    (g:=fun _ => 0) fun x hx => ?_).trans (lintegral_zero)
  have hn : x∉Metric.ball o ((R:ℝ)+1) := fun h => hx (Metric.ball_subset_closedBall h)
  simp only [radialCutoff_zero_outside o R hn,ENNReal.coe_zero]

theorem cutoffMeasure_mass_le (o : Y) (R : ℕ) (μ : Measure Y) :
    cutoffMeasure o R μ univ≤μ (Metric.closedBall o ((R:ℝ)+1)) := by
  let K := Metric.closedBall o ((R:ℝ)+1)
  have he : cutoffMeasure o R μ univ = cutoffMeasure o R μ K := by
    rw [← union_compl_self K,measure_union disjoint_compl_right
      Metric.isClosed_closedBall.measurableSet.compl,cutoffMeasure_compl_closedBall_zero,add_zero]
  rw [he]
  exact cutoffMeasure_le o R μ K

lemma BorelSquareSequence.localPush_closedBall_bounded {p : TowerLimit} {o : Y}
    (A : BorelSquareSequence Y p o) (R : ℕ) :
    ∃ C : ℝ≥0, ∀ k, A.localPush k (Metric.closedBall o ((R:ℝ)+1))≤(C:ℝ≥0∞) := by
  let K := Metric.closedBall o ((R:ℝ)+1)
  have hpos : (R:ℝ)+1<(2:ℝ)^(R+2) := by
    exact_mod_cast (by
      have h : R+2<2^(R+2) := Nat.lt_pow_self (by decide : 1<(2:ℕ))
      omega : R+1<2^(R+2))
  have hsub : K ⊆ Metric.ball o ((2:ℝ)^(R+2)) := Metric.closedBall_subset_ball hpos
  obtain ⟨M,hM⟩ := eventually_atTop.mp (A.localPush_eventually_ball_bound (R+2))
  let f (k : ℕ) := (A.localPush k K).toNNReal
  let C := max ((128:ℝ≥0)^(R+2+1)) ((Finset.range M).sup f)
  refine ⟨C,?_⟩
  intro k
  by_cases hk : M≤k
  · refine (measure_mono hsub).trans ((hM k hk).trans ?_)
    have he : (128:ℝ≥0∞)^(R+2+1)=(((128:ℝ≥0)^(R+2+1)):ℝ≥0∞) := by
      simp only [ENNReal.coe_ofNat]
    rw [he]
    exact ENNReal.coe_le_coe.mpr (le_max_left _ _)
  · have hfin : A.localPush k K≠∞ := measure_ne_top _ _
    rw [← ENNReal.coe_toNNReal hfin,ENNReal.coe_le_coe]
    exact (Finset.le_sup (f:=f) (Finset.mem_range.mpr (lt_of_not_ge hk))).trans (le_max_right _ _)

def BorelSquareSequence.finitePush {p : TowerLimit} {o : Y}
    (A : BorelSquareSequence Y p o) (k : ℕ) : FiniteMeasure Y :=
  ⟨A.localPush k,inferInstance⟩

omit [MetricSpace Y] [BorelSpace Y] in
lemma finiteMeasure_comap_map_closed_support (μ : FiniteMeasure Y) {K : Set Y}
    (hK : MeasurableSet K) (hμ : (μ : Measure Y) Kᶜ=0) :
    (μ.comap (Subtype.val : K → Y)).map Subtype.val=μ := by
  apply Subtype.ext
  change Measure.map Subtype.val ((μ : Measure Y).comap (Subtype.val : K → Y))=_
  rw [(MeasurableEmbedding.subtype_coe hK).map_comap,Subtype.range_coe,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)]
  rfl

theorem BorelSquareSequence.cutoff_subsequence [ProperSpace Y] [SecondCountableTopology Y]
    {p : TowerLimit} {o : Y} (A : BorelSquareSequence Y p o) :
    ∃ (m : ℕ→ℕ) (ν : ℕ → FiniteMeasure Y), StrictMono m ∧
      ∀ R, Tendsto (fun k => finiteCutoff o R (A.finitePush (m k))) atTop (𝓝 (ν R)) := by
  classical
  let K (R : ℕ) := Metric.closedBall o ((R:ℝ)+1)
  letI (R : ℕ) : CompactSpace (K R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  letI (R : ℕ) : Nonempty (K R) := ⟨⟨o,Metric.mem_closedBall_self (by positivity)⟩⟩
  choose C hC using A.localPush_closedBall_bounded
  let μ (R k : ℕ) : FiniteMeasure Y := finiteCutoff o R (A.finitePush k)
  let τ (R k : ℕ) : FiniteMeasure (K R) := (μ R k).comap Subtype.val
  let J (R : ℕ) := Set.Icc (0:ℝ≥0) (C R) × ProbabilityMeasure (K R)
  letI (R : ℕ) : CompactSpace (Set.Icc (0:ℝ≥0) (C R)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let a (k R : ℕ) : J R :=
    (⟨(τ R k).mass,zero_le _,by
      apply (FiniteMeasure.mass_comap_le _ _).trans
      have hh := (cutoffMeasure_mass_le o R (A.localPush k)).trans (hC R k)
      have hm : ((μ R k).mass:ℝ≥0∞)=(μ R k : Measure Y) univ := FiniteMeasure.ennreal_mass
      exact ENNReal.coe_le_coe.mp (hm.le.trans hh)⟩,
      (τ R k).normalize)
  obtain ⟨u,_,m,hm,hu⟩ :=
    (isCompact_univ : IsCompact (univ : Set ((R : ℕ)→J R))).tendsto_subseq
      (x:=a) fun _ => mem_univ _
  let build (R : ℕ) (b : J R) : FiniteMeasure Y :=
    (b.1.val • b.2.toFiniteMeasure).map Subtype.val
  have hbuild (R : ℕ) : Continuous (build R) :=
    (FiniteMeasure.continuous_map continuous_subtype_val).comp
      ((continuous_subtype_val.comp continuous_fst).smul
        (ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_snd))
  have he (R k : ℕ) : build R (a k R)=μ R k := by
    change ((τ R k).mass • (τ R k).normalize.toFiniteMeasure).map Subtype.val=μ R k
    rw [← (τ R k).self_eq_mass_smul_normalize]
    exact finiteMeasure_comap_map_closed_support (μ R k) Metric.isClosed_closedBall.measurableSet
      (cutoffMeasure_compl_closedBall_zero o R (A.localPush k))
  refine ⟨m,fun R => build R (u R),hm,fun R => ?_⟩
  have hh := (hbuild R).continuousAt.tendsto.comp (tendsto_pi_nhds.mp hu R)
  change Tendsto (fun k => build R (a (m k) R)) atTop _ at hh
  simpa only [he] using hh

#print axioms finiteCutoff_continuous
#print axioms BorelSquareSequence.cutoff_subsequence

end Measure
end
end SparseBranching
