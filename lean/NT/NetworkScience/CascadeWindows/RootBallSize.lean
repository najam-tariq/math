import NT.NetworkScience.CascadeWindows.PathLabels
import NT.NetworkScience.CascadeWindows.PathExterior
import NT.NetworkScience.CascadeWindows.RootedPatterns

open Set Finset SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

namespace Watts

open unitInterval

def consecutiveEdges {V : Type*} : {k : ℕ} → (Fin (k+1) ↪ V) → Finset (Sym2 V)
  | 0, _ => ∅
  | _+1, f => pathEdges f

@[simp] theorem consecutiveEdges_card {V : Type*} {k : ℕ} (f : Fin (k+1) ↪ V) :
    (consecutiveEdges f).card=k := by
  cases k <;> simp [consecutiveEdges]

theorem consecutiveEdges_nondiag {V : Type*} {k : ℕ} (f : Fin (k+1) ↪ V) :
    ∀ e∈consecutiveEdges f, ¬e.IsDiag := by
  cases k
  · simp [consecutiveEdges]
  · exact pathEdges_nondiag f

theorem walkLabels_forced {V : Type*} {G : SimpleGraph V}
    {u v : V} {k : ℕ} (w : G.Walk u v) (hp : w.IsPath) (hk : w.length=k) :
    (↑(consecutiveEdges (walkLabels w hp hk)) : Set (Sym2 V)) ⊆ G.edgeSet := by
  cases k with
  | zero => simp [consecutiveEdges]
  | succ m =>
    intro e he
    obtain ⟨i,rfl⟩ := (mem_pathEdges_iff (walkLabels w hp hk) e).mp he
    exact walkLabels_adj w hp hk i

abbrev BallLabels {V : Type*} (seed : V) (r : ℕ) := Σ k : Fin (r+1), RootEmbedding k.val seed

def labelEnd {V : Type*} {seed : V} {r : ℕ} (f : BallLabels seed r) : V :=
  f.2.val (Fin.last f.1.val)

def forcedLabelEvent {V : Type*} {seed : V} {r : ℕ} (f : BallLabels seed r) :
    Set (SimpleGraph V) := {G | (↑(consecutiveEdges f.2.val) : Set (Sym2 V)) ⊆ G.edgeSet}

noncomputable def presentLabels {V : Type*} [Finite V] (G : SimpleGraph V) (seed : V) (r : ℕ) :
    Finset (BallLabels seed r) := by
  classical
  letI : Fintype (BallLabels seed r) := Fintype.ofFinite _
  exact univ.filter (fun f => G∈forcedLabelEvent f)

theorem presentLabels_mem {V : Type*} [Finite V] (G : SimpleGraph V) (seed : V) (r : ℕ)
    (f : BallLabels seed r) : f∈presentLabels G seed r ↔ G∈forcedLabelEvent f := by
  classical
  simp [presentLabels]

/-- Loop erasure gives a simple path to each vertex in a fixed ball.
Different endpoints supply distinct present labels. -/
theorem explorationBall_card_le_present {V : Type*} [Finite V] (G : SimpleGraph V)
    (seed : V) (r : ℕ) :
    Nat.card (explorationBall G seed r) ≤ (presentLabels G seed r).card := by
  classical
  have h (x : explorationBall G seed r) :
      ∃ f ∈ presentLabels G seed r, labelEnd f=x.val := by
    obtain ⟨p,hp⟩ := x.property
    let w := p.bypass
    let f := walkLabels w (p.bypass_isPath) rfl
    let L : BallLabels seed r := ⟨⟨w.length,Nat.lt_succ_iff.mpr (p.length_bypass_le.trans hp)⟩,
      ⟨f,walkLabels_zero w _ _⟩⟩
    have hE : G∈forcedLabelEvent L := by
      change (↑(consecutiveEdges f):Set (Sym2 V))⊆G.edgeSet
      exact walkLabels_forced w p.bypass_isPath rfl
    exact ⟨L,(presentLabels_mem G seed r L).mpr hE,w.getVert_length⟩
  choose chooseLabel hlabel hend using h
  let map (x : explorationBall G seed r) : ↑(presentLabels G seed r) := ⟨chooseLabel x,hlabel x⟩
  have hinj : Function.Injective map := by
    intro x y hxy
    have he := congrArg (fun f : ↑(presentLabels G seed r) => labelEnd f.val) hxy
    change labelEnd (chooseLabel x)=labelEnd (chooseLabel y) at he
    exact Subtype.ext ((hend x).symm.trans (he.trans (hend y)))
  exact (Nat.card_le_card_of_injective _ hinj).trans_eq (by simp [Nat.card_eq_fintype_card])

noncomputable def countLabels {V : Type*} [Finite V] (seed : V) (r : ℕ)
    (G : SimpleGraph V) : ℝ≥0∞ :=
  (presentLabels G seed r).card

theorem countLabels_sum {V : Type*} [Finite V] {seed : V} {r : ℕ} [Fintype (BallLabels seed r)]
    (G : SimpleGraph V) :
    countLabels seed r G = ∑ f : BallLabels seed r, (forcedLabelEvent f).indicator (fun _ => (1:ℝ≥0∞)) G := by
  classical
  unfold countLabels
  have hc : ((presentLabels G seed r).card : ℝ≥0∞) = ∑ _f ∈ presentLabels G seed r, (1:ℝ≥0∞) := by simp
  rw [hc]
  rw [show presentLabels G seed r =
    (univ : Finset (BallLabels seed r)).filter (fun f => G∈forcedLabelEvent f) from
    by ext; simp [presentLabels_mem]]
  rw [Finset.sum_filter]
  simp [Set.indicator_apply]

theorem forcedLabelEvent_measurable {V : Type*} {seed : V} {r : ℕ} (f : BallLabels seed r) :
    MeasurableSet (forcedLabelEvent f) := by
  simpa [forcedLabelEvent,edgeCylinder] using edgeCylinder_measurable (consecutiveEdges f.2.val) ∅

/-- A first moment bound on the number of simple rooted paths,
summed over all lengths up to the chosen radius. -/
theorem ball_count_mean_bound {V : Type*} [Fintype V] (p : I) (seed : V) (r : ℕ) :
    (∫⁻ G, countLabels seed r G ∂binomialRandom V p) ≤
      ∑ k : Fin (r+1), ((Fintype.card V:ℝ≥0∞)*(toNNReal p:ℝ≥0∞))^k.val := by
  classical
  letI (k : Fin (r+1)) : Fintype (RootEmbedding k.val seed) := Fintype.ofFinite _
  letI : Fintype (BallLabels seed r) := Sigma.instFintype
  simp_rw [countLabels_sum (seed:=seed) (r:=r)]
  rw [lintegral_finset_sum _ (fun f _ => measurable_const.indicator (forcedLabelEvent_measurable f))]
  simp_rw [lintegral_indicator_const (forcedLabelEvent_measurable _),one_mul]
  simp_rw [forcedLabelEvent,binomial_forced_edges p _ (consecutiveEdges_nondiag _),
    consecutiveEdges_card]
  rw [Fintype.sum_sigma]
  apply sum_le_sum
  intro k _
  change (∑ _ : RootEmbedding k.val seed, (toNNReal p:ℝ≥0∞)^k.val) ≤ _
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_pow]
  have h := rooted_embedding_card k.val seed
  rw [Nat.card_eq_fintype_card] at h
  have hc : (Fintype.card (RootEmbedding k.val seed) : ℝ≥0∞) ≤
      (Fintype.card V : ℝ≥0∞)^k.val := by exact_mod_cast h
  exact mul_le_mul_left hc _

theorem countLabels_measurable {V : Type*} [Finite V] (seed : V) (r : ℕ) :
    Measurable (countLabels seed r) := by
  classical
  letI : Fintype (BallLabels seed r) := Fintype.ofFinite _
  change Measurable (fun G : SimpleGraph V => countLabels seed r G)
  simp_rw [countLabels_sum (seed:=seed) (r:=r)]
  exact Finset.measurable_sum _ (fun f _ => measurable_const.indicator (forcedLabelEvent_measurable f))

/-- A fixed-radius rooted ball occupies a vanishing fraction of
the binomial random graph, uniformly along any sequence of seeds. -/
theorem exploration_ball_fraction_small {z : ℝ} (hz : 0 ≤ z) {ε : ℝ} (hε : 0 < ε)
    (r : ℕ) (seed : ∀ n : ℕ, Fin (n+1)) :
    Tendsto (fun n : ℕ => (binomialRandom (Fin (n+1)) (erParam z n)
      {G | ε*((n:ℝ)+1) ≤ (Nat.card (explorationBall G (seed n) r):ℝ)}).toReal)
      atTop (𝓝 0) := by
  classical
  let C : ℝ≥0∞ := ∑ k : Fin (r+1), (ENNReal.ofReal z)^k.val
  have hC : C ≠ ⊤ := ENNReal.sum_ne_top.2 (fun _ _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  let upper := fun n : ℕ => C.toReal / (ε*((n:ℝ)+1))
  have hupper : Tendsto upper atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop (hn.const_mul_atTop hε)
  refine squeeze_zero' (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) ?_ hupper
  apply Eventually.of_forall
  intro n
  let μ := binomialRandom (Fin (n+1)) (erParam z n)
  let Z := fun k : ℕ => countLabels (seed k) r
  let δ := ε*((n:ℝ)+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsub : {G : SimpleGraph (Fin (n+1)) | δ ≤ (Nat.card (explorationBall G (seed n) r):ℝ)}
      ⊆ {G | ENNReal.ofReal δ ≤ Z n G} := by
    intro G hG
    have hcard := explorationBall_card_le_present G (seed n) r
    have h := ENNReal.ofReal_le_ofReal (show δ ≤ (Nat.card (explorationBall G (seed n) r):ℝ) from hG)
    rw [ENNReal.ofReal_natCast] at h
    exact h.trans (by
      change (Nat.card (explorationBall G (seed n) r):ℝ≥0∞) ≤ ((presentLabels G (seed n) r).card:ℝ≥0∞)
      exact_mod_cast hcard)
  have hint : (∫⁻ G, Z n G ∂μ) ≤ C := by
    refine (ball_count_mean_bound (erParam z n) (seed n) r).trans ?_
    apply sum_le_sum
    intro k _
    apply pow_le_pow_left'
    have hn : 0 < (n:ℝ)+1 := by positivity
    have hp : (erParam z n : ℝ) ≤ z / ((n:ℝ)+1) :=
      max_le (div_nonneg hz hn.le) (min_le_left _ _)
    have hpn : ((n:ℝ)+1)*(erParam z n : ℝ) ≤ z := by
      have h := mul_le_mul_of_nonneg_left hp hn.le
      rwa [mul_div_cancel₀ _ hn.ne'] at h
    have hreal := ENNReal.ofReal_le_ofReal hpn
    have h₁ : ENNReal.ofReal ((n:ℝ)+1) = ((n+1:ℕ):ℝ≥0∞) := by
      rw [← Nat.cast_succ,ENNReal.ofReal_natCast]
    have h₂ : ENNReal.ofReal (erParam z n:ℝ) = (toNNReal (erParam z n):ℝ≥0∞) := by
      change ENNReal.ofReal ((toNNReal (erParam z n):ℝ≥0):ℝ) = _
      exact @ENNReal.ofReal_coe_nnreal (toNNReal (erParam z n))
    rw [ENNReal.ofReal_mul hn.le,h₁,h₂] at hreal
    simpa only [Fintype.card_fin] using hreal
  have hδ₀ : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  have hmarkov := meas_ge_le_lintegral_div (μ:=μ) (countLabels_measurable (seed n) r).aemeasurable
    hδ₀ ENNReal.ofReal_ne_top
  have hmeasure := (measure_mono (μ:=μ) hsub).trans
    (hmarkov.trans (ENNReal.div_le_div_right hint _))
  have ht : C / ENNReal.ofReal δ ≠ ⊤ :=
    ENNReal.div_ne_top hC hδ₀
  have h := ENNReal.toReal_mono ht hmeasure
  rwa [ENNReal.toReal_div,ENNReal.toReal_ofReal hδ.le] at h

#print axioms exploration_ball_fraction_small

end Watts
