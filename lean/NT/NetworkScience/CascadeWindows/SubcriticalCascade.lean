import NT.NetworkScience.CascadeWindows.FiniteCascadeRegimes
import NT.NetworkScience.CascadeWindows.RootBallSize
import NT.NetworkScience.CascadeWindows.PathProbability
import NT.NetworkScience.CascadeWindows.WattsOffspring

open Set Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Topology BigOperators

namespace Watts

/-- Thresholds are positive simultaneously at every vertex under
the actual product law; no condition on the random graph is needed. -/
theorem marks_positive_ae {V : Type*} [Fintype V] (L : Law) :
    ∀ᵐ φ ∂(Measure.pi fun _ : V => thresholdMeasure L), ∀ v, 0<φ v := by
  classical
  refine ae_all_iff.mpr (fun v => ?_)
  have hp := measurePreserving_eval (μ:=fun _ : V => thresholdMeasure L) v
  have hzero : thresholdMeasure L {t : ℝ | ¬ 0<t}=0 := ae_iff.mp (thresholdMeasure_positive_ae L)
  rw [← hp.map_eq,Measure.map_apply hp.measurable
    (show MeasurableSet {t : ℝ | ¬0<t} from measurableSet_Ioi.compl)] at hzero
  exact ae_iff.mpr hzero

def largeCascadeEvent {V : Type*} [Fintype V] [DecidableEq V]
    (seed : V) (a : ℝ) : Set (SimpleGraph V × (V → ℝ)) :=
  {ω | a ≤ ((finalActive ω.1 ω.2 seed).card:ℝ)}

noncomputable def largeCascadeAtSeed (L : Law) (z ε : ℝ)
    (n : ℕ) (seed : Fin (n+1)) : ℝ :=
  (markedGraphMeasure (Fin (n+1)) (erParam z n) L
    (largeCascadeEvent seed (ε*((n:ℝ)+1)))).toReal

/-- A large cascade must have one of three causes at each fixed
depth: a path collision, a large local ball, or a long vulnerable
path. The exceptional nonpositive threshold event has probability zero. -/
theorem largeCascade_probability_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : I) (L : Law) (seed : V) (a : ℝ) (m : ℕ) (hm : m ≤ Fintype.card V) :
    (markedGraphMeasure V p L (largeCascadeEvent seed a)).toReal ≤
      (binomialRandom V p {G | ¬UniqueShortPaths G seed (m+1)}).toReal +
      (binomialRandom V p {G | a ≤ (Nat.card (explorationBall G seed m):ℝ)}).toReal +
      (markedGraphMeasure V p L (vulnerablePathEvent seed (m+1))).toReal := by
  classical
  let μ := markedGraphMeasure V p L
  let C : Set (SimpleGraph V) := {G | ¬UniqueShortPaths G seed (m+1)}
  let B : Set (SimpleGraph V) := {G | a ≤ (Nat.card (explorationBall G seed m):ℝ)}
  let Z : Set (V → ℝ) := {φ | ¬∀ v, 0<φ v}
  let P := vulnerablePathEvent seed (m+1)
  have hZ : (Measure.pi (fun _ : V => thresholdMeasure L)) Z=0 :=
    ae_iff.mp (marks_positive_ae L)
  have hsub : largeCascadeEvent seed a ⊆
      ((C ×ˢ univ) ∪ (B ×ˢ univ)) ∪ P ∪ (univ ×ˢ Z) := by
    rintro ⟨G,φ⟩ hG
    by_cases hc : G∈C
    · exact Or.inl (Or.inl (Or.inl ⟨hc,mem_univ _⟩))
    by_cases hb : G∈B
    · exact Or.inl (Or.inl (Or.inr ⟨hb,mem_univ _⟩))
    by_cases hp : (G,φ)∈P
    · exact Or.inl (Or.inr hp)
    by_cases hz : φ∈Z
    · exact Or.inr ⟨mem_univ _,hz⟩
    exfalso
    have hpos : ∀ v, 0<φ v := not_not.mp hz
    have huniq : UniqueShortPaths G seed (m+1) := not_not.mp hc
    have hquiet : ¬∃ v, ∃ w : G.Walk seed v, w.IsPath ∧ w.length=m+1 ∧
      ∀ x∈w.support, x≠seed → IsVulnerable G φ x := hp
    have hstab := cascade_stops_under_unique_paths G φ hpos seed m huniq hquiet
    have he : finalActive G φ seed = activeAfter G φ seed m := hstab _ hm
    have hle : (finalActive G φ seed).card ≤ Nat.card (explorationBall G seed m) := by
      let f (v : ↑(finalActive G φ seed)) : explorationBall G seed m :=
        ⟨v.val,by
          let x : V := v.val
          have hv : x∈activeAfter G φ seed m :=
            (congrArg (fun A : Finset V => x∈A) he).mp v.property
          obtain ⟨w,_,hw,_⟩ := active_paths G φ hpos seed m x hv
          exact ⟨w,hw⟩⟩
      have hi : Function.Injective f := by
        intro u v h
        have hp := congrArg (fun x : explorationBall G seed m => x.val) h
        exact Subtype.ext hp
      have h := Nat.card_le_card_of_injective f hi
      simpa [Nat.card_eq_fintype_card] using h
    exact hb ((show a ≤ ((finalActive G φ seed).card:ℝ) from hG).trans (by exact_mod_cast hle))
  have hmul : μ (largeCascadeEvent seed a) ≤
      μ (C ×ˢ univ) + μ (B ×ˢ univ) + μ P + μ (univ ×ˢ Z) := calc
    _ ≤ μ (((C ×ˢ univ) ∪ (B ×ˢ univ)) ∪ P ∪ (univ ×ˢ Z)) := measure_mono hsub
    _ ≤ μ (((C ×ˢ univ) ∪ (B ×ˢ univ)) ∪ P) + μ (univ ×ˢ Z) := measure_union_le _ _
    _ ≤ μ ((C ×ˢ univ) ∪ (B ×ˢ univ)) + μ P + μ (univ ×ˢ Z) :=
      add_le_add (measure_union_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
  have hC : μ (C ×ˢ (univ : Set (V → ℝ))) = binomialRandom V p C := by
    simp [μ,markedGraphMeasure,Measure.prod_prod]
  have hB : μ (B ×ˢ (univ : Set (V → ℝ))) = binomialRandom V p B := by
    simp [μ,markedGraphMeasure,Measure.prod_prod]
  have hzero : μ ((univ : Set (SimpleGraph V)) ×ˢ Z)=0 := by
    simp [μ,markedGraphMeasure,Measure.prod_prod,hZ]
  rw [hC,hB,hzero,add_zero] at hmul
  have hfinite : binomialRandom V p C + binomialRandom V p B + μ P ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨measure_ne_top _ _,measure_ne_top _ _⟩,measure_ne_top _ _⟩
  have h := ENNReal.toReal_mono hfinite hmul
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,measure_ne_top _ _⟩)
      (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
  exact h

/-- Subcritical cascades from an arbitrary sequence of deterministic
seeds are sublinear in probability on the actual finite graph. -/
theorem subcritical_fixed_seed (L : Law) {z ε : ℝ} (hz : 0 < z)
    (hε : 0 < ε) (hsubcrit : response L z < 1) (seed : ∀ n : ℕ, Fin (n+1)) :
    Tendsto (fun n => largeCascadeAtSeed L z ε n (seed n)) atTop (𝓝 0) := by
  have hR : 0 ≤ response L z := by
    rw [response_eq_z_poissonTest]
    exact mul_nonneg hz.le (poissonTest_nonneg L hz.le (by decide : 0 < (2:ℕ)))
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall (fun _ => lt_of_lt_of_le ha ENNReal.toReal_nonneg)
  · intro a ha
    have ht := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (show |response L z| < 1 by rwa [abs_of_nonneg hR])).const_mul z
    rw [mul_zero] at ht
    obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds ha)).exists
    change z * response L z ^ m < a at hm
    obtain ⟨b,hb,hpath⟩ := vulnerable_path_asymptotic_bound L hz.le m seed
    have hc := unique_short_paths_with_high_probability_at hz.le (m+1) seed
    have hn := exploration_ball_fraction_small hz.le hε m seed
    have hsum := (hc.add hn).add hb
    rw [zero_add,zero_add] at hsum
    filter_upwards [hsum.eventually (gt_mem_nhds hm),eventually_ge_atTop m] with n hsum' hn'
    have he := largeCascade_probability_le (erParam z n) L (seed n) (ε*((n:ℝ)+1)) m
      (by rw [Fintype.card_fin]; omega)
    exact lt_of_le_of_lt (he.trans (add_le_add le_rfl (hpath n))) hsum'

/-- A pointwise upper bound on all fixed-seed probabilities also
bounds the mixed experiment with an independent PMF on the seed. -/
theorem seed_mixture_le {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype S] (μ : Measure X) [IsProbabilityMeasure μ]
    (root : PMF S) (E : S → Set X) {c : ℝ≥0∞} (h : ∀ s, μ (E s) ≤ c) :
    (μ.prod root.toMeasure) {ω : X×S | ω.1∈E ω.2} ≤ c := by
  classical
  have he : {ω : X×S | ω.1∈E ω.2} = ⋃ s, E s ×ˢ ({s} : Set S) := by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun h => ⟨ω.2,h,rfl⟩,by rintro ⟨s,hs,rfl⟩; exact hs⟩
  rw [he]
  refine (measure_iUnion_le _).trans ?_
  simp_rw [Measure.prod_prod,root.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  exact (ENNReal.tsum_le_tsum (fun s => mul_le_mul_left (h s) _)).trans_eq
    (by rw [ENNReal.tsum_mul_left,root.tsum_coe,mul_one])

/-- The subcritical half of the finite-graph claim, for the original
experiment with independent thresholds and a uniform single seed. -/
theorem subcritical_single_seed_cascade (L : Law) {z ε : ℝ} (hz : 0 < z)
    (hε : 0 < ε) (hsubcrit : response L z < 1) :
    Tendsto (macroscopicProbability L z ε) atTop (𝓝 0) := by
  classical
  let E (n : ℕ) := fun seed : Fin (n+1) => largeCascadeEvent seed (ε*((n:ℝ)+1))
  let μ (n : ℕ) := markedGraphMeasure (Fin (n+1)) (erParam z n) L
  have hmax (n : ℕ) : ∃ s : Fin (n+1), ∀ t, μ n (E n t) ≤ μ n (E n s) := by
    obtain ⟨s,_,hs⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n+1)))
      (fun s => μ n (E n s)) Finset.univ_nonempty
    exact ⟨s,fun t => hs t (Finset.mem_univ _)⟩
  choose seed hseed using hmax
  have hlim := subcritical_fixed_seed L hz hε hsubcrit seed
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) ?_ hlim
  intro n
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (seed_mixture_le (μ n) (PMF.uniformOfFintype (Fin (n+1))) (E n) (hseed n))

#print axioms subcritical_single_seed_cascade

end Watts
