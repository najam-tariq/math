import NT.NetworkScience.CascadeWindows.PathLabels
import NT.NetworkScience.CascadeWindows.PathExterior
import NT.NetworkScience.CascadeWindows.RootedPatterns
import NT.NetworkScience.CascadeWindows.ExteriorLimit

open Set Finset Filter MeasureTheory SimpleGraph
open scoped ENNReal NNReal unitInterval Topology BigOperators

namespace Watts

open unitInterval

/-- The event of a simple vulnerable path of the indicated length
starting at the fixed seed. The seed need not be vulnerable. -/
def vulnerablePathEvent {V : Type*} [Fintype V] (seed : V) (k : ℕ) :
    Set (SimpleGraph V × (V → ℝ)) := by
  classical
  exact {ω | ∃ v, ∃ w : ω.1.Walk seed v,
    w.IsPath ∧ w.length=k ∧ ∀ x∈w.support, x≠seed → IsVulnerable ω.1 ω.2 x}

theorem vulnerablePath_subset_screens {V : Type*} [Fintype V] [DecidableEq V]
    (seed : V) (m : ℕ) :
    vulnerablePathEvent seed (m+1) ⊆ ⋃ f : RootEmbedding (m+1) seed,
      externalScreen (pathEdges f.val) (exteriorEdges f.val) (pathInterior f.val)
        (fun _ => 2) := by
  classical
  rintro ω ⟨v,w,hw,hl,hm⟩
  let f := walkLabels w hw hl
  have hf₀ : f 0=seed := walkLabels_zero w hw hl
  have hforce : (↑(pathEdges f) : Set (Sym2 V)) ⊆ ω.1.edgeSet := by
    intro e he
    obtain ⟨i,rfl⟩ := (mem_pathEdges_iff f e).mp he
    exact walkLabels_adj w hw hl i
  refine mem_iUnion.mpr ⟨⟨f,hf₀⟩,hforce,?_⟩
  intro i
  have hmem : pathInterior f i∈w.support := w.getVert_mem_support _
  have hne : pathInterior f i≠seed := by
    rw [pathInterior_apply,← hf₀]
    intro he
    have he' : i.val+1=0 := congrArg Fin.val (f.injective he)
    omega
  have hv := (hm (pathInterior f i) hmem hne).2
  have hcount := two_add_exterior_le_degree f ω.1 i hforce
  change ω.2 (pathInterior f i) ≤ cut (2+(presentAmong ω.1 (exteriorEdges f i)).card)
  exact hv.trans (cut_antitone hcount (by omega))

/-- First-moment bound for an actual finite-graph vulnerable path.
Tests at every interior vertex use the two mandatory neighbors and
only the present exterior edges; the terminal vertex is not tested. -/
theorem vulnerable_path_probability_bound {V : Type*} [Fintype V]
    (p : I) (L : Law) (seed : V) (m : ℕ) :
    markedGraphMeasure V p L (vulnerablePathEvent seed (m+1)) ≤
      ((Fintype.card V:ℝ≥0∞) * (toNNReal p : ℝ≥0∞))^(m+1) *
        (markedTestSum p L 2 (Fintype.card V-(m+2)))^m := by
  classical
  let J := RootEmbedding (m+1) seed
  letI : Fintype J := Fintype.ofFinite _
  let E := fun f : J =>
    externalScreen (pathEdges f.val) (exteriorEdges f.val) (pathInterior f.val)
      (fun _ => 2)
  have hrow (f : J) :
      markedGraphMeasure V p L (E f) ≤
        (toNNReal p : ℝ≥0∞)^(m+1) *
          (markedTestSum p L 2 (Fintype.card V-(m+2)))^m := by
    have h := bound_external_screen p L (pathEdges f.val) (exteriorEdges f.val)
      (pathInterior f.val) (fun _ => 2) (pathEdges_nondiag _)
      (exteriorEdges_nondiag _) (pathEdges_disjoint_exterior _)
      (exteriorEdges_pairwise _) (fun _ => Nat.succ_pos 1)
    simpa [E] using h
  unfold E at hrow
  refine ((measure_mono (vulnerablePath_subset_screens seed m)).trans (measure_iUnion_le _)).trans ?_
  apply (ENNReal.tsum_le_tsum hrow).trans
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_pow,← mul_assoc]
  apply mul_le_mul_left
  apply mul_le_mul_left
  have hc := rooted_embedding_card (m+1) seed
  rw [Nat.card_eq_fintype_card] at hc
  exact_mod_cast hc

/-- The finite bound converges to z times the mth power of the exact
Watts response. The two-degree offset is the path-interior degree,
not a degree resampling assumption. -/
theorem vulnerable_path_asymptotic_bound (L : Law) {z : ℝ} (hz : 0 ≤ z) (m : ℕ)
    (seed : ∀ n : ℕ, Fin (n+1)) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 (z*response L z ^ m)) ∧
      ∀ n, (markedGraphMeasure (Fin (n+1)) (erParam z n) L
        (vulnerablePathEvent (seed n) (m+1))).toReal ≤ b n := by
  let b : ℕ → ℝ := fun n =>
    (((n:ℝ)+1)*(erParam z n:ℝ))^(m+1) *
      ((markedTestSum (erParam z n) L 2 (n+1-(m+2))).toReal)^m
  have hrate : Tendsto (fun n : ℕ => ((n:ℝ)+1)*(erParam z n:ℝ)) atTop (𝓝 z) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => z) atTop (𝓝 z)).congr'
    obtain ⟨M,hM⟩ := exists_nat_gt z
    filter_upwards [eventually_ge_atTop M] with n hn
    have hp : 0 < (n:ℝ)+1 := by positivity
    have hle : z ≤ (n:ℝ)+1 := hM.le.trans
      ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
    rw [erParam_value hz hle,mul_div_cancel₀ _ hp.ne']
  have hlim := (hrate.pow (m+1)).mul ((exterior_marked_test_limit L hz m).pow m)
  have he : z^(m+1) * poissonTest L z 2 ^ m = z*response L z ^ m := by
    rw [response_eq_z_poissonTest L z,mul_pow,pow_succ',mul_assoc]
  rw [he] at hlim
  refine ⟨b,hlim,?_⟩
  intro n
  have h := vulnerable_path_probability_bound (erParam z n) L (seed n) m
  have hfinite : ((Fintype.card (Fin (n+1)):ℝ≥0∞) * (toNNReal (erParam z n) : ℝ≥0∞))^(m+1) *
        (markedTestSum (erParam z n) L 2 (Fintype.card (Fin (n+1))-(m+2)))^m ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top))
      (ENNReal.pow_ne_top (markedTestSum_ne_top _ _ _ _))
  have hu := ENNReal.toReal_mono hfinite h
  simp only [b,ENNReal.toReal_mul,ENNReal.toReal_pow,Fintype.card_fin,
    ENNReal.coe_toReal,Nat.cast_add,Nat.cast_one] at hu ⊢
  exact hu

#print axioms vulnerable_path_asymptotic_bound

end Watts
