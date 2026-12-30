import NT.NetworkScience.CascadeWindows.EdgeCylinders
import Mathlib

open scoped ENNReal NNReal BigOperators Topology unitInterval Finset

namespace Watts

open Set Filter MeasureTheory unitInterval SimpleGraph

abbrev RootEmbedding (k : ℕ) {V : Type*} (seed : V) :=
  {f : Fin (k+1) ↪ V // f 0=seed}

theorem rooted_embedding_card {V : Type*} [Fintype V] (k : ℕ) (seed : V) :
    Nat.card (RootEmbedding k seed) ≤ (Fintype.card V)^k := by
  classical
  let f : RootEmbedding k seed → (Fin k → V) := fun j i => j.val i.succ
  have hinj : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact Fin.cases (u.property.trans v.property.symm) (fun j => congrFun h j) i
  exact (Nat.card_le_card_of_injective _ hinj).trans_eq (by simp [Nat.card_eq_fintype_card])

noncomputable def patternEdges {V : Type*} {k : ℕ} (H : SimpleGraph (Fin (k+1)))
    (j : Fin (k+1) ↪ V) : Finset (Sym2 V) := by
  classical
  exact H.edgeFinset.map j.sym2Map

@[simp] theorem patternEdges_card {V : Type*} {k : ℕ} (H : SimpleGraph (Fin (k+1)))
    [DecidableRel H.Adj] (j : Fin (k+1) ↪ V) :
    (patternEdges H j).card=H.edgeFinset.card := by
  classical
  simp only [patternEdges,Finset.card_map,edgeFinset_card,← Nat.card_eq_fintype_card]

theorem patternEdges_nondiag {V : Type*} {k : ℕ} (H : SimpleGraph (Fin (k+1)))
    (j : Fin (k+1) ↪ V) :
    ∀ e ∈ patternEdges H j, ¬e.IsDiag := by
  classical
  intro e he
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp he
  change ¬ (u.map j).IsDiag
  rw [Sym2.isDiag_map j.injective]
  exact H.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp hu)

/-- The presence event for a labelled copy of a fixed pattern at
the given seed. Nonedges need not be preserved. -/
def rootedPatternEvent {V : Type*} {k : ℕ} (H : SimpleGraph (Fin (k+1)))
    (seed : V) : Set (SimpleGraph V) :=
  ⋃ f : RootEmbedding k seed, edgeCylinder (patternEdges H f.val) ∅

/-- A finite first-moment bound for any particular rooted edge pattern.
Only k vertices are free to choose because the root is prescribed. -/
theorem binomial_rooted_pattern_bound {V : Type*} [Fintype V] (p : I)
    {k : ℕ} (H : SimpleGraph (Fin (k+1))) [DecidableRel H.Adj] (seed : V) :
    binomialRandom V p (rootedPatternEvent H seed) ≤
      ((Fintype.card V : ℕ) : ℝ≥0∞)^k * (toNNReal p : ℝ≥0∞)^H.edgeFinset.card := by
  classical
  letI : Fintype (RootEmbedding k seed) := Fintype.ofFinite _
  unfold rootedPatternEvent
  refine (measure_iUnion_le _).trans ?_
  simp_rw [binomial_edge_cylinder p _ ∅ (by simp) (patternEdges_nondiag H _) (by simp),
    Finset.card_empty,pow_zero,mul_one,patternEdges_card]
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply mul_le_mul_left
  have h := rooted_embedding_card k seed
  rw [Nat.card_eq_fintype_card] at h
  exact_mod_cast h

noncomputable def erParam (z : ℝ) (n : ℕ) : I :=
  ⟨max 0 (min (z/((n:ℝ)+1)) 1),le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

theorem erParam_value {z : ℝ} (hz : 0 ≤ z) {n : ℕ} (hn : z ≤ (n:ℝ)+1) :
    (erParam z n : ℝ) = z/((n:ℝ)+1) := by
  change max 0 (min (z/((n:ℝ)+1)) 1) = _
  rw [min_eq_left ((div_le_one (by positivity)).mpr hn),
    max_eq_right (div_nonneg hz (by positivity))]

/-- A fixed rooted pattern with at least one more edge than its free
vertices has vanishing probability at p=z/(n+1). The upper bound allows
every embedding fixing the root. -/
theorem sparse_rooted_pattern_vanishes_at {z : ℝ} (hz : 0 ≤ z)
    {k : ℕ} (H : SimpleGraph (Fin (k+1))) [DecidableRel H.Adj]
    (hedges : k+1 ≤ H.edgeFinset.card) (seed : ∀ n : ℕ, Fin (n+1)) :
    Tendsto (fun n : ℕ =>
      (binomialRandom (Fin (n+1)) (erParam z n) (rootedPatternEvent H (seed n))).toReal)
      atTop (𝓝 0) := by
  classical
  let e := H.edgeFinset.card
  have hlim : Tendsto (fun n : ℕ => z^e/((n:ℝ)+1)) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (z^e)).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun n : ℕ => z^e/(((n+1:ℕ):ℝ))) atTop (𝓝 0) at h
    simpa only [Nat.cast_add,Nat.cast_one] using h
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hlim
  obtain ⟨B,hB⟩ := exists_nat_gt z
  filter_upwards [eventually_ge_atTop B] with n hn
  have hn' : z ≤ (n:ℝ)+1 :=
    (hB.le.trans (Nat.cast_le.mpr hn)).trans (le_add_of_nonneg_right zero_le_one)
  have hraw := binomial_rooted_pattern_bound (V:=Fin (n+1)) (erParam z n) H (seed n)
  have hfin : ((Fintype.card (Fin (n+1)) : ℝ≥0∞)^k *
      (toNNReal (erParam z n) : ℝ≥0∞)^e) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  have hreal := ENNReal.toReal_mono hfin hraw
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,
    Fintype.card_fin,ENNReal.coe_toReal,Nat.cast_add,Nat.cast_one] at hreal
  change _ ≤ ((n:ℝ)+1)^k*((erParam z n : ℝ)^e) at hreal
  rw [erParam_value hz hn'] at hreal
  have hbase : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hpos : 0 < (n:ℝ)+1 := by positivity
  apply hreal.trans
  rw [div_pow]
  have hmono : (((n:ℝ)+1)^(k+1)) ≤ ((n:ℝ)+1)^e :=
    pow_le_pow_right₀ hbase hedges
  have hratio : ((n:ℝ)+1)^k / ((n:ℝ)+1)^e ≤ 1/((n:ℝ)+1) := by
    apply (div_le_div_iff₀ (pow_pos hpos _) hpos).mpr
    rw [one_mul,← pow_succ]
    exact hmono
  calc
    _ = z^e*(((n:ℝ)+1)^k/((n:ℝ)+1)^e) := by ring
    _ ≤ z^e*(1/((n:ℝ)+1)) := mul_le_mul_of_nonneg_left hratio (pow_nonneg hz _)
    _ = _ := by ring

theorem sparse_rooted_pattern_vanishes {z : ℝ} (hz : 0 ≤ z)
    {k : ℕ} (H : SimpleGraph (Fin (k+1))) [DecidableRel H.Adj]
    (hedges : k+1 ≤ H.edgeFinset.card) :
    Tendsto (fun n : ℕ =>
      (binomialRandom (Fin (n+1)) (erParam z n) (rootedPatternEvent H (0:Fin (n+1)))).toReal)
      atTop (𝓝 0) :=
  sparse_rooted_pattern_vanishes_at hz H hedges (fun _ => 0)

#print axioms sparse_rooted_pattern_vanishes

end Watts
