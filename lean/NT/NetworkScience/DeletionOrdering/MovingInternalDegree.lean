import NT.NetworkScience.DeletionOrdering.HypergeometricSizes
import NT.NetworkScience.DeletionOrdering.InternalProfile

open Finset Filter
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section
namespace Pairing
open Match SubsetSample FiniteAverage

private theorem mask_decidable_irrel {L R : Type*} (d : DecidableEq R)
    (e : L ↪ R) (S : Finset R) :
    @readMask L R d e S = @readMask L R (Classical.decEq R) e S :=
  congrArg (fun d => @readMask L R d e S) (Subsingleton.elim _ _)

lemma table_degree_mean_repr {n : ℕ} {M : Counts} {i : Type3} (k : ℕ) (v : TypeVertices n i) :
    FiniteAverage.mean (fun p : Full (stubColor (n := n)) M => degreeIndicator k p v) =
      tableObservable (stubColor (n := n)) M i (vertexLabels v)
        (countIndicator (L := Fin (degree i)) k) := by
  simp only [FiniteAverage.mean,tableObservable,degreeIndicator,internalDegree,countIndicator,mask_decidable_irrel]

lemma table_degree_pair_mean_repr {n : ℕ} {M : Counts} {i : Type3} (k : ℕ)
    (v w : TypeVertices n i) (hw : v≠w) :
    FiniteAverage.mean (fun p : Full (stubColor (n := n)) M => degreeIndicator k p v*degreeIndicator k p w) =
      tableObservable (stubColor (n := n)) M i (twoVertexLabels v w hw)
        (fun mask => countIndicator k (mask ∘ Sum.inl)*countIndicator k (mask ∘ Sum.inr)) := by
  simp only [FiniteAverage.mean,tableObservable,degreeIndicator,internalDegree,countIndicator,mask_decidable_irrel]
  rfl

set_option maxHeartbeats 2500000 in
/-- Empirical internal stub-degree convergence for arbitrary feasible
tables along divergent compatible populations, provided only that
the diagonal density of the selected type approaches its reference
value. The covariance is bounded via the two-label-block limit. -/
theorem moving_empirical_internal_degree (plus : Bool) (i : Type3) (k : ℕ)
    (size : ℕ→ℕ) (M : ℕ → Counts) [∀ n, Nonempty (Full (stubColor (n := size n+1)) (M n))]
    (hsize : Tendsto (fun n => ((size n+1:ℕ):ℝ)) atTop atTop)
    (hK : Tendsto (fun n => (M n i i:ℝ)/((size n+1:ℕ):ℝ)) atTop (𝓝 (diagonalRate plus i:ℝ)))
    {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n : ℕ =>
      FiniteAverage.mean (fun p : Full (stubColor (n := size n+1)) (M n) =>
        if ε ≤ |FiniteAverage.mean (fun v : TypeVertices (size n+1) i => degreeIndicator k p v) -
          binomialMass (degree i) k (internalParameter plus i)| then 1 else 0)) atTop (𝓝 0) := by
  let Ω (n : ℕ) := Full (stubColor (n := size n+1)) (M n)
  let V (n : ℕ) := TypeVertices (size n+1) i
  letI (n : ℕ) : Nonempty (V n) := ⟨leftVertex (size n) i⟩
  let f (n : ℕ) (p : Ω n) (v : V n) := degreeIndicator k p v
  let m := binomialMass (degree i) k (internalParameter plus i)
  let g := countIndicator (L := Fin (degree i)) k
  let g₂ (mask : Fin (degree i) ⊕ Fin (degree i) → Bool) :=
    g (mask ∘ Sum.inl)*g (mask ∘ Sum.inr)
  let p₁ (n : ℕ) := tableObservable (stubColor (n := size n+1)) (M n) i
    (vertexLabels (leftVertex (size n) i)) g
  let p₂ (n : ℕ) := tableObservable (stubColor (n := size n+1)) (M n) i
    (twoVertexLabels (leftVertex (size n) i) (rightVertex (size n) i) (distinct_vertices (size n) i)) g₂
  have hRow : Tendsto (fun n => (Fintype.card (Row (stubColor (n := size n+1)) i):ℝ)/((size n+1:ℕ):ℝ))
      atTop (𝓝 (rowRate i:ℝ)) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by
      change (rowRate i:ℝ) = (Fintype.card (Row (stubColor (n := size n+1)) i):ℝ)/((size n+1:ℕ):ℝ)
      rw [stubRow_card,Nat.cast_mul,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
  have hle : ∀ᶠ n in atTop, M n i i ≤ Fintype.card (Row (stubColor (n := size n+1)) i) := by
    exact Eventually.of_forall fun n => by
      let p : Ω n := Classical.choice inferInstance
      rw [← rowInternal_card p i]
      exact Finset.card_le_univ _
  have hObs {L : Type} [Fintype L] [DecidableEq L]
      (e : ∀ n, L ↪ Row (stubColor (n := size n+1)) i) (a : (L→Bool)→ℝ) :
      Tendsto (fun n => tableObservable (stubColor (n := size n+1)) (M n) i (e n) a) atTop
        (𝓝 (iidExpectation (internalParameter plus i) a)) :=
    tableObservable_sizes (fun n => size n+1) _ M i e
      (diagonalRate plus i) (rowRate i) (Nat.cast_pos.mpr (diagonalRate_pos plus i))
      (Nat.cast_lt.mpr (diagonalRate_lt plus i)) hsize hle hK hRow a
  have h₁ : Tendsto p₁ atTop (𝓝 m) := by
    simpa only [p₁,g,iid_countIndicator,Fintype.card_fin,m] using
      hObs (fun n => vertexLabels (leftVertex (size n) i)) g
  have h₂ : Tendsto p₂ atTop (𝓝 (m^2)) := by
    have he := hObs (fun n => twoVertexLabels (leftVertex (size n) i) (rightVertex (size n) i)
      (distinct_vertices (size n) i)) g₂
    simpa only [p₂,g₂,iidExpectation_sum_product,g,iid_countIndicator,Fintype.card_fin,m,pow_two] using he
  have hV : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop := by
    have hc (j : Type3) : 0 < ((![120000,55000,3000] : Type3→ℕ) j:ℝ) := by
      fin_cases j <;> norm_num
    have he (n : ℕ) : (Fintype.card (V n):ℝ)=((size n+1:ℕ):ℝ) * ((![120000,55000,3000] : Type3→ℕ) i:ℝ) := by
      have hcard : Fintype.card (V n)=vertices (size n+1) i := Fintype.card_fin _
      rw [hcard,vertices,Nat.cast_mul]
    simp_rw [he]
    exact hsize.atTop_mul_const (hc i)
  have hp (n : ℕ) (v : V n) : FiniteAverage.mean (fun p : Ω n => f n p v)=p₁ n := by
    dsimp only [f,p₁]
    rw [table_degree_mean_repr]
    exact tableObservable_binding_independent (stubColor (n := size n+1)) (M n) i
      (vertexLabels v) (vertexLabels (leftVertex (size n) i)) g
  have hq (n : ℕ) (v w : V n) (h : v≠w) :
      FiniteAverage.mean (fun p : Ω n => f n p v*f n p w)=p₂ n := by
    dsimp only [f,p₂]
    rw [table_degree_pair_mean_repr k v w h]
    exact tableObservable_binding_independent (stubColor (n := size n+1)) (M n) i
      (twoVertexLabels v w h) (twoVertexLabels (leftVertex (size n) i)
        (rightVertex (size n) i) (distinct_vertices (size n) i)) g₂
  have hq₀ (n : ℕ) : 0≤p₂ n := by
    rw [← hq n (leftVertex (size n) i) (rightVertex (size n) i) (distinct_vertices (size n) i)]
    exact div_nonneg (Finset.sum_nonneg fun p _ =>
      mul_nonneg (degreeIndicator_nonneg _ _ _) (degreeIndicator_nonneg _ _ _)) (Nat.cast_nonneg _)
  exact empirical_probability_tendsto f m
    (empirical_error_tendsto f (fun n p v => degreeIndicator_nonneg _ _ _)
      (fun n p v => degreeIndicator_le_one _ _ _) p₁ p₂ m hq₀ hp hq hV h₁ h₂) ε hε

#print axioms moving_empirical_internal_degree

end Pairing
end
end Newman
