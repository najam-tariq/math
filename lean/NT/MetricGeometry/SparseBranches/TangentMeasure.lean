import NT.MetricGeometry.SparseBranches.TangentCutoffs

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace SparseBranching
noncomputable section

variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Consistency of nested cutoff limits at the level of measures. -/
theorem cutoff_limit_consistency {μ : ℕ → FiniteMeasure Y} {ν : ℕ → FiniteMeasure Y} {o : Y}
    (h : ∀ R, Tendsto (fun k => finiteCutoff o R (μ k)) atTop (𝓝 (ν R))) {R S : ℕ}
    (hrs : R<S) :
    cutoffMeasure o R (ν S)=ν R := by
  have ht := (finiteCutoff_continuous (o:=o) (R:=R)).continuousAt.tendsto.comp (h S)
  have hh (k : ℕ) : finiteCutoff o R (finiteCutoff o S (μ k))=finiteCutoff o R (μ k) := by
    apply Subtype.ext
    exact cutoffMeasure_absorb o R S hrs (μ k)
  have he : finiteCutoff o R (ν S)=ν R := by
    apply tendsto_nhds_unique _ (h R)
    change Tendsto (fun k => finiteCutoff o R (finiteCutoff o S (μ k))) atTop _ at ht
    simpa only [hh] using ht
  exact congrArg FiniteMeasure.toMeasure he

theorem cutoff_limit_restrict_consistency {μ : ℕ → FiniteMeasure Y} {ν : ℕ → FiniteMeasure Y}
    {o : Y} (h : ∀ R, Tendsto (fun k => finiteCutoff o R (μ k)) atTop (𝓝 (ν R))) {R S : ℕ}
    (hrs : R≤S) :
    (ν S : Measure Y).restrict (Metric.closedBall o (R:ℝ)) =
      (ν R : Measure Y).restrict (Metric.closedBall o (R:ℝ)) := by
  rcases hrs.eq_or_lt with rfl|hlt
  · rfl
  · rw [← cutoff_limit_consistency h hlt,cutoffMeasure_closedBall]

def ballExhaustion (o : Y) (n : ℕ) : Set Y := Metric.closedBall o (n:ℝ)

omit [MeasurableSpace Y] [BorelSpace Y] in
lemma ballExhaustion_mono (o : Y) : Monotone (ballExhaustion o) :=
  fun _ _ h => Metric.closedBall_subset_closedBall (by exact_mod_cast h)

lemma ballExhaustion_measurable (o : Y) (n : ℕ) : MeasurableSet (ballExhaustion o n) :=
  Metric.isClosed_closedBall.measurableSet

omit [MeasurableSpace Y] [BorelSpace Y] in
lemma ballExhaustion_union (o : Y) : ⋃ n, ballExhaustion o n=univ := by
  ext x
  simp only [mem_iUnion,mem_univ,iff_true]
  obtain ⟨n,hn⟩ := exists_nat_ge (dist x o)
  exact ⟨n,hn⟩

def assembledMeasure (o : Y) (ν : ℕ → FiniteMeasure Y) : Measure Y :=
  Measure.sum fun n => (ν n : Measure Y).restrict (disjointed (ballExhaustion o) n)

omit [MeasurableSpace Y] [BorelSpace Y] in
lemma ballExhaustion_disjoint_shell {o : Y} {R n : ℕ} (h : R<n) :
    ballExhaustion o R ∩ disjointed (ballExhaustion o) n=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx,hn⟩
  exact hn.2 (Finset.le_sup (f:=ballExhaustion o) (Finset.mem_Iio.mpr h) hx)

theorem assembledMeasure_restrict (o : Y) (ν : ℕ → FiniteMeasure Y)
    (h : ∀ R S, R≤S → (ν S : Measure Y).restrict (ballExhaustion o R)=
      (ν R : Measure Y).restrict (ballExhaustion o R)) (R : ℕ) :
    (assembledMeasure o ν).restrict (ballExhaustion o R)=
      (ν R : Measure Y).restrict (ballExhaustion o R) := by
  classical
  let K := ballExhaustion o
  let T := disjointed K
  have hm := ballExhaustion_measurable o
  have ht : ∀ n, MeasurableSet (T n) := MeasurableSet.disjointed hm
  have hT : ∀ n, T n⊆K n := disjointed_le K
  have hE : ∀ n,
      ((ν n : Measure Y).restrict (T n)).restrict (K R) =
        ((ν R : Measure Y).restrict (K R)).restrict (T n) := by
    intro n
    by_cases hn : n≤R
    · rw [Measure.restrict_restrict (hm R),Measure.restrict_restrict (ht n),inter_comm (K R)]
      have hsub : T n∩K R⊆K n := inter_subset_left.trans (hT n)
      rw [← Measure.restrict_restrict_of_subset hsub,← h n R hn,
        Measure.restrict_restrict_of_subset hsub]
    · have he : K R∩T n=∅ := ballExhaustion_disjoint_shell (lt_of_not_ge hn)
      rw [Measure.restrict_restrict (hm R),Measure.restrict_restrict (ht n),inter_comm (T n),he]
      simp
  change (Measure.sum fun n => (ν n : Measure Y).restrict (T n)).restrict (K R) = _
  calc
    _ = Measure.sum (fun n => ((ν n : Measure Y).restrict (T n)).restrict (K R)) :=
      Measure.restrict_sum _ (hm R)
    _ = Measure.sum (fun n => ((ν R : Measure Y).restrict (K R)).restrict (T n)) :=
      congrArg Measure.sum (funext hE)
    _ = _ := by
      rw [← Measure.restrict_iUnion (disjoint_disjointed K) ht]
      have hU : ⋃ n, T n=univ := by
        dsimp only [T]
        rw [iUnion_disjointed]
        exact ballExhaustion_union o
      rw [hU,Measure.restrict_univ]

theorem assembledMeasure_locallyFinite (o : Y) (ν : ℕ → FiniteMeasure Y)
    (h : ∀ R S, R≤S → (ν S : Measure Y).restrict (ballExhaustion o R)=
      (ν R : Measure Y).restrict (ballExhaustion o R)) :
    IsLocallyFiniteMeasure (assembledMeasure o ν) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨R,hR⟩ := exists_nat_gt (dist x o)
  have hx : ballExhaustion o R∈𝓝 x :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hR) Metric.ball_subset_closedBall
  refine ⟨ballExhaustion o R,hx,?_⟩
  have he := congrArg (fun μ : Measure Y => μ univ) (assembledMeasure_restrict o ν h R)
  change ((assembledMeasure o ν).restrict (ballExhaustion o R)) univ =
    ((ν R : Measure Y).restrict (ballExhaustion o R)) univ at he
  rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ] at he
  rw [he]
  exact measure_lt_top (ν R : Measure Y) _

omit [MetricSpace Y] [BorelSpace Y] in
lemma lintegral_restrict_of_zero_outside (μ : Measure Y) {s : Set Y} (hs : MeasurableSet s)
    (f : Y → ℝ≥0∞) (hf : ∀ x∉s, f x=0) :
    (∫⁻ x, f x ∂μ.restrict s)=∫⁻ x, f x ∂μ := by
  rw [← lintegral_indicator hs]
  refine lintegral_congr fun x => ?_
  by_cases hx : x∈s
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx,hf x hx]

lemma cutoff_lintegral_eq_of_zero_outside (o : Y) (R : ℕ) (μ : Measure Y)
    (f : Y →ᵇ ℝ≥0) (hf : ∀ x∉ballExhaustion o R, f x=0) :
    (∫⁻ x, (f x:ℝ≥0∞) ∂cutoffMeasure o R μ)=∫⁻ x, (f x:ℝ≥0∞) ∂μ := by
  have hmf : Measurable (fun x : Y => (f x:ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  have he : (∫⁻ x, (f x:ℝ≥0∞) ∂cutoffMeasure o R μ) =
      ∫⁻ x, (radialCutoff o R x:ℝ≥0∞)*(f x:ℝ≥0∞) ∂μ :=
    lintegral_withDensity_eq_lintegral_mul _ (cutoffMeasure_measurable_weight o R) hmf
  rw [he]
  apply lintegral_congr
  intro x
  by_cases hx : x∈ballExhaustion o R
  · simp only [radialCutoff_one_on_ball o R hx,ENNReal.coe_one,one_mul]
  · simp only [hf x hx,ENNReal.coe_zero,mul_zero]

/-- The local cutoff limits assemble to a locally finite measure
and the original sequence converges against every nonnegative
continuous compactly supported test along the chosen subsequence. -/
theorem assemble_cutoff_limits {μ : ℕ → FiniteMeasure Y} {ν : ℕ → FiniteMeasure Y} {o : Y}
    (h : ∀ R, Tendsto (fun k => finiteCutoff o R (μ k)) atTop (𝓝 (ν R))) :
    ∃ ξ : Measure Y, IsLocallyFiniteMeasure ξ ∧
      ∀ (f : Y →ᵇ ℝ≥0), HasCompactSupport f →
        Tendsto (fun k => ∫⁻ x, (f x:ℝ≥0∞) ∂(μ k : Measure Y)) atTop (𝓝 (∫⁻ x, (f x:ℝ≥0∞) ∂ξ)) := by
  have hcon (R S : ℕ) (hrs : R≤S) := cutoff_limit_restrict_consistency h hrs
  let ξ := assembledMeasure o ν
  refine ⟨ξ,assembledMeasure_locallyFinite o ν hcon,?_⟩
  intro f hf
  obtain ⟨r,hr⟩ := hf.isBounded.subset_closedBall o
  obtain ⟨R,hR⟩ := exists_nat_ge r
  have hsub : tsupport f ⊆ ballExhaustion o R :=
    hr.trans (Metric.closedBall_subset_closedBall hR)
  have hf0 : ∀ x∉ballExhaustion o R, f x=0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport (fun ht => hx (hsub ht))
  have hξ : (∫⁻ x, (f x:ℝ≥0∞) ∂ξ)=∫⁻ x, (f x:ℝ≥0∞) ∂(ν R : Measure Y) := by
    rw [← lintegral_restrict_of_zero_outside ξ (ballExhaustion_measurable o R)
      (fun x => (f x:ℝ≥0∞)) (fun x hx => by simp [hf0 x hx]),
      ← lintegral_restrict_of_zero_outside (ν R : Measure Y) (ballExhaustion_measurable o R)
      (fun x => (f x:ℝ≥0∞)) (fun x hx => by simp [hf0 x hx])]
    rw [assembledMeasure_restrict o ν hcon R]
  rw [hξ]
  have ht := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp (h R) f
  have he (k : ℕ) :
      (∫⁻ x, (f x:ℝ≥0∞) ∂(finiteCutoff o R (μ k) : Measure Y))=
        ∫⁻ x, (f x:ℝ≥0∞) ∂(μ k : Measure Y) :=
    cutoff_lintegral_eq_of_zero_outside o R (μ k) f hf0
  simpa only [he] using ht

/-- Along a further common square subsequence, the normalized
local pushforwards converge vaguely on the pointed metric model. -/
theorem BorelSquareSequence.vague_subsequence [ProperSpace Y] [SecondCountableTopology Y]
    {p : TowerLimit} {o : Y} (A : BorelSquareSequence Y p o) :
    ∃ (m : ℕ→ℕ) (ξ : Measure Y), StrictMono m ∧ IsLocallyFiniteMeasure ξ ∧
      ∀ (f : Y →ᵇ ℝ≥0), HasCompactSupport f →
        Tendsto (fun k => ∫⁻ x, (f x:ℝ≥0∞) ∂(A.localPush (m k))) atTop
          (𝓝 (∫⁻ x, (f x:ℝ≥0∞) ∂ξ)) := by
  obtain ⟨m,ν,hm,hν⟩ := A.cutoff_subsequence
  obtain ⟨ξ,hξ,ht⟩ := assemble_cutoff_limits hν
  exact ⟨m,ξ,hm,hξ,ht⟩

#print axioms assembledMeasure_restrict
#print axioms BorelSquareSequence.vague_subsequence

end
end SparseBranching
