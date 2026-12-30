import NT.DynamicalSystems.AutonomousAttractor.SmoothResponseChoice
import NT.DynamicalSystems.AutonomousAttractor.ClockExceptionCountability

namespace AutonomousStrange

open Set Filter Function MeasureTheory
open scoped Topology NNReal
noncomputable section

variable {P X : Type*} [TopologicalSpace P] [MetricSpace X]

/-- The uniform geometric bound gives joint parameter and state continuity
of the discounted graph for continuous backward maps. -/
theorem responseGraph_joint_continuous (F : P → X ≃ₜ X)
    (hF : Continuous (fun z : P×X => (F z.1).symm z.2))
    {ρ M : ℝ} (hr₀ : 0≤ρ) (hr₁ : ρ<1) {h : X→ℝ} (hc : Continuous h)
    (hB : ∀ x, |h x|≤M) :
    Continuous (fun z : P×X => responseGraph (F z.1) ρ h z.2) := by
  have hiter (n : ℕ) : Continuous (fun z : P×X => ((F z.1).symm^[n]) z.2) := by
    induction n with
    | zero => exact continuous_snd
    | succ n ih =>
      simpa only [iterate_succ_apply'] using hF.comp (continuous_fst.prodMk ih)
  apply continuous_tsum (fun n => continuous_const.mul (hc.comp (hiter (n+1))))
    ((summable_geometric_of_lt_one hr₀ hr₁).mul_right M)
  intro n z
  change ‖ρ^n * h (((F z.1).symm^[n+1]) z.2)‖ ≤ ρ^n*M
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr₀ _)]
  exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg hr₀ _)

/-- A bounded Lipschitz constant is a closed parameter condition: it is the
intersection of the closed distance inequalities for each fixed pair. -/
theorem isClosed_lipschitz_parameters (G : P → X → ℝ) (hG : Continuous (uncurry G)) (L : ℝ≥0) :
    IsClosed {p | LipschitzWith L (G p)} := by
  let H (q : X×X) : Set P :=
    {p | dist (G p q.1) (G p q.2) ≤ (L:ℝ)*dist q.1 q.2}
  have he : {p | LipschitzWith L (G p)} = ⋂ q : X×X, H q := by
    ext p
    simp only [mem_setOf_eq,mem_iInter,H,Prod.forall]
    exact ⟨fun h x y => h.dist_le_mul x y,LipschitzWith.of_dist_le_mul⟩
  rw [he]
  apply isClosed_iInter
  intro q
  have hA (x : X) : Continuous (fun p => G p x) := hG.comp (continuous_id.prodMk continuous_const)
  exact isClosed_le ((hA q.1).dist (hA q.2)) continuous_const

variable [MeasurableSpace P] [BorelSpace P]

/-- Allowing arbitrary Lipschitz constants is the union over natural
integer bounds, so its negation remains Borel. -/
theorem measurableSet_nonLipschitz_parameters (G : P→X→ℝ) (hG : Continuous (uncurry G)) :
    MeasurableSet {p | ¬∃ L : ℝ≥0, LipschitzWith L (G p)} := by
  have he : {p | ∃ L : ℝ≥0, LipschitzWith L (G p)} =
      ⋃ n : ℕ, {p | LipschitzWith (n:ℝ≥0) (G p)} := by
    ext p
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨L,hL⟩
      obtain ⟨n,hn⟩ := exists_nat_ge (L:ℝ)
      exact ⟨n,hL.weaken (by exact_mod_cast hn)⟩
    · rintro ⟨n,hn⟩
      exact ⟨n,hn⟩
  change MeasurableSet ({p | ∃ L : ℝ≥0, LipschitzWith L (G p)}ᶜ)
  rw [he]
  exact (MeasurableSet.iUnion fun n : ℕ => (isClosed_lipschitz_parameters G hG (n:ℝ≥0)).measurableSet).compl

/-- Select a single rational coefficient and a single smooth forcing on a
Borel set of positive measure. The supplied set consists of parameters
with the exponentially close same-phase pairs of the manuscript. -/
theorem select_smooth_response_on_positive_measure [CompactSpace X]
    (μ : Measure P) (F : P → X ≃ₜ X)
    (hFInv : Continuous (fun z : P×X => (F z.1).symm z.2)) {S : Set P}
    (hS : MeasurableSet S) (hPos : 0 < μ S)
    (phase fiber : X→UnitAddCircle) {J K : ℝ≥0}
    (hPhase : LipschitzWith J phase) (hFiber : LipschitzWith K fiber)
    (hpairs : ∀ p ∈ S, Nonempty (SmoothResponsePair (F p) phase fiber))
    (hMin : ∀ p ∈ S, ForwardMinimal (F p : X→X))
    (hLip : ∀ p ∈ S, ∃ D, LipschitzWith D (F p : X→X)) :
    ∃ i : SmoothResponseChoice, ∃ T ⊆ S, MeasurableSet T ∧ 0 < μ T ∧
      ∀ p ∈ T, let g := responseGraph (F p) (responseChoiceRho i) (responseChoiceOn i phase fiber)
        (∀ x, ¬ LipschitzNear g x) ∧ IsCompact (range (fun x => (x,g x))) ∧
        ∀ z : X×ℝ,
          {w | MapClusterPt w atTop (fun n : ℕ =>
            (responseMap (F p) (responseChoiceRho i) (responseChoiceOn i phase fiber))^[n] z)} =
            range (fun x => (x,g x)) := by
  let G (i : SmoothResponseChoice) (p : P) :=
    responseGraph (F p) (responseChoiceRho i) (responseChoiceOn i phase fiber)
  let U (i : SmoothResponseChoice) := S ∩ {p | ¬∃ L : ℝ≥0, LipschitzWith L (G i p)}
  have hfC (i : SmoothResponseChoice) := responseChoiceOn_lipschitz i hPhase hFiber
  have hU (i : SmoothResponseChoice) : MeasurableSet (U i) := by
    obtain ⟨C,hC⟩ := hfC i
    apply hS.inter
    exact measurableSet_nonLipschitz_parameters (G i) (responseGraph_joint_continuous F hFInv
      (responseChoiceRho_pos i).le (responseChoiceRho_lt_one i) hC.continuous
      (responseChoiceOn_bound i phase fiber))
  have hCover : S = ⋃ i, U i := by
    ext p
    constructor
    · intro hp
      obtain ⟨d⟩ := hpairs p hp
      obtain ⟨i,hi⟩ := smoothResponseChoice_exists (F p) hPhase.continuous hFiber d
      exact mem_iUnion.mpr ⟨i,hp,hi⟩
    · intro hp
      obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      exact hi.1
  obtain ⟨i,hi⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (show μ (⋃ i, U i) ≠ 0 by rw [← hCover]; exact hPos.ne')
  refine ⟨i,U i,inter_subset_left,hU i,hi,?_⟩
  intro p hp
  obtain ⟨C,hC⟩ := hfC i
  obtain ⟨D,hD⟩ := hLip p hp.1
  have hr := responseChoiceRho_pos i
  have hr₁ := responseChoiceRho_lt_one i
  have hb := responseChoiceOn_bound i phase fiber
  have hg := responseGraph_continuous (F p) hr.le hr₁ hC.continuous hb
  refine ⟨nowhere_lipschitz_of_minimal (hMin p hp.1) hD hC hr
      (responseGraph_equation (F p) hr.le hr₁ _ hb) hp.2,
    isCompact_range (continuous_id.prodMk hg),?_⟩
  exact graph_is_full_forward_limit (F p) (hMin p hp.1) hr.le hr₁ hC.continuous hb

/-- First choose one smooth forcing and one rational response coefficient on
a positive-measure Borel set, then one eligible clock on a subset of full
incoming measure. The rough graph and dense section rotation hold on the
same final set. -/
theorem select_smooth_response_and_clock_on_positive_measure [CompactSpace X]
    [SecondCountableTopology X] [Nonempty X] [SecondCountableTopology P]
    (μ : Measure P) [SFinite μ] (initial : ℕ) (F : P → X ≃ₜ X)
    (hF : Continuous (fun z : P×X => F z.1 z.2))
    (hFInv : Continuous (fun z : P×X => (F z.1).symm z.2))
    {S : Set P} (hS : MeasurableSet S) (hPos : 0 < μ S)
    (phase fiber : X→UnitAddCircle) {J K : ℝ≥0}
    (hPhase : LipschitzWith J phase) (hFiber : LipschitzWith K fiber)
    (hSurj : Surjective phase) (α : P → ℝ)
    (hRot : ∀ p ∈ S, ∀ x, phase (F p x) = phase x + (α p:UnitAddCircle))
    (hpairs : ∀ p ∈ S, Nonempty (SmoothResponsePair (F p) phase fiber))
    (hMin : ∀ p ∈ S, ForwardMinimal (F p : X→X))
    (hLip : ∀ p ∈ S, ∃ D, LipschitzWith D (F p : X→X)) :
    ∃ (i : SmoothResponseChoice) (d : ClockDenominators), d.q 0 = initial+2 ∧ Irrational d.beta ∧
      ∃ T ⊆ S, MeasurableSet T ∧ 0 < μ T ∧
        ∀ p ∈ T, (∀ x, ¬ LipschitzNear
          (responseGraph (F p) (responseChoiceRho i) (responseChoiceOn i phase fiber)) x) ∧
          (∀ z, DenseRange (fun n : ℕ =>
            (ClockMinimalSet.turn (F p) (d.beta:UnitAddCircle))^[n] z)) ∧
          DenseRange (fun k : ℤ => k • ((d.beta:UnitAddCircle),(α p:UnitAddCircle))) := by
  obtain ⟨i,U,hUS,hU,hUp,hResponse⟩ :=
    select_smooth_response_on_positive_measure μ F hFInv hS hPos phase fiber hPhase hFiber hpairs hMin hLip
  obtain ⟨d,hq,hi,T,hTU,hT,_,hTp,hProd,hDense⟩ :=
    ClockMinimalSet.select_clock_with_dense_section μ initial (fun p => (F p : X→X))
      hF hU hUp (fun p hp => hMin p (hUS hp)) phase hPhase.continuous hSurj α
      (fun p hp => hRot p (hUS hp))
  exact ⟨i,d,hq,hi,T,hTU.trans hUS,hT,hTp,
    fun p hp => ⟨(hResponse p (hTU hp)).1,hProd p hp,hDense p hp⟩⟩

#print axioms responseGraph_joint_continuous
#print axioms measurableSet_nonLipschitz_parameters
#print axioms select_smooth_response_on_positive_measure
#print axioms select_smooth_response_and_clock_on_positive_measure

end
end AutonomousStrange
