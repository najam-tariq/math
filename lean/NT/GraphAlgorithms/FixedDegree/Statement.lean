import NT.GraphAlgorithms.FixedDegree.Clique
import NT.GraphAlgorithms.FixedDegree.Graph

open Finset
open scoped BigOperators

namespace FixedDegree

/-- The squared difference along an unordered edge. -/
noncomputable def edgeDifference {α : Type*} (f : α → ℝ) : Sym2 α → ℝ :=
  Sym2.lift ⟨fun a b => (f a-f b)^2, fun a b => by ring⟩

@[simp] theorem edgeDifference_mk {α : Type*} (f : α → ℝ) (a b : α) :
    edgeDifference f s(a,b) = (f a-f b)^2 := rfl

/-- Combinatorial weighted Laplacian as an unordered edge sum. -/
noncomputable def weightedForm {α : Type*} [Fintype α] (G : SimpleGraph α)
    (w : G.edgeSet → ℝ) (f : α → ℝ) : ℝ := by
  classical
  letI := Fintype.ofFinite G.edgeSet
  exact ∑ e : G.edgeSet, w e * edgeDifference f e.val

def Approximates {α : Type*} [Fintype α] (G : SimpleGraph α) (w : G.edgeSet → ℝ) (κ : ℝ) : Prop :=
  ∀ f : α → ℝ, cliqueForm f ≤ weightedForm G w f ∧ weightedForm G w f ≤ κ * cliqueForm f

/-- The fixed-average-degree, asymptotic lower bound in BSS, with the
two quadratic-form inequalities from their definition of approximation. -/
def FixedDegreeConjecture : Prop :=
  ∀ d : ℝ, 2 < d → ∀ κ : ℝ, κ < ramanujanBound d →
    ∃ threshold : ℕ,
      ∀ (α : Type) [Fintype α] (G : SimpleGraph α) (w : G.edgeSet → ℝ),
        threshold ≤ Fintype.card α → G.Connected → (∀ e, 0 < w e) →
        ordinaryAverageDegree G = d → ¬ Approximates G w κ

/-- The missing existence input, stated as an unbounded-order family of
cubic networks that satisfy the rational spectral gap used in the proof. -/
def UnboundedBaseFamily : Prop :=
  ∀ m : ℕ, ∃ n k : ℕ, ∃ G : Network (Fin (n+1)) (Fin k),
    m ≤ n+1 ∧ G.Cubic ∧ G.BaseGap

theorem cliqueForm_pair_sum {α : Type*} [Fintype α] (f : α → ℝ) :
    cliqueForm f = (∑ i : α, ∑ j : α, (f i-f j)^2)/2 := by
  have h (i j : α) : (f i-f j)^2 = f i^2+f j^2-2*f i*f j := by ring
  unfold cliqueForm sqNorm
  have hcross : (∑ i : α, ∑ j : α, 2*f i*f j) = 2*(∑ i : α, f i)^2 := by
    calc
      _ = ∑ i : α, (2*f i)*(∑ j : α, f j) :=
        sum_congr rfl (fun i _ => (mul_sum _ _ _).symm)
      _ = _ := by rw [← sum_mul,← mul_sum]; ring
  simp_rw [h,sum_sub_distrib]
  rw [hcross]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  ring

theorem cliqueForm_eq_complete_laplacian {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) :
    cliqueForm f = Matrix.toLinearMap₂' ℝ ((⊤ : SimpleGraph α).lapMatrix ℝ) f f := by
  rw [SimpleGraph.lapMatrix_toLinearMap₂', cliqueForm_pair_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : i=j <;> simp [h]

theorem cliqueForm_pos {α : Type*} [Fintype α] {f : α → ℝ} {i j : α}
    (hne : f i ≠ f j) : 0 < cliqueForm f := by
  classical
  rw [cliqueForm_pair_sum]
  apply div_pos _ (by norm_num)
  apply sum_pos' (fun a _ => sum_nonneg fun b _ => sq_nonneg _)
  refine ⟨i,mem_univ _,?_⟩
  apply sum_pos' (fun b _ => sq_nonneg _)
  exact ⟨j,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩

namespace Network

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Positive weights of the explicit support before the global scaling to
match the clique. The equivalence ensures each unordered edge is counted once. -/
noncomputable def weights (G : Network V E) (e : G.graph.edgeSet) : ℝ :=
  1 / Path.resistance (G.edgeEquiv.symm e).2.val

theorem weights_segment (G : Network V E) (a : Segments E) :
    G.weights (G.edgeEquiv a) = if a.2.val = 0 ∨ a.2.val = 999 then 2/3 else 1 := by
  rw [weights,Equiv.symm_apply_apply,Path.resistance_eq a.2.isLt]
  split <;> norm_num

theorem weights_pos (G : Network V E) (e : G.graph.edgeSet) : 0 < G.weights e :=
  div_pos zero_lt_one (Path.resistance_pos (G.edgeEquiv.symm e).2.isLt)

theorem eq_energy (G : Network V E) (f : VertexOf V E → ℝ) :
    weightedForm G.graph G.weights f = G.energy f := by
  classical
  letI := Fintype.ofFinite G.graph.edgeSet
  unfold weightedForm
  change (∑ e : G.graph.edgeSet, G.weights e * edgeDifference f e.val) = _
  rw [← Fintype.sum_equiv G.edgeEquiv (fun a => G.weights (G.edgeEquiv a) *
    edgeDifference f (G.edgeEquiv a).val) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  unfold Network.energy
  apply sum_congr rfl
  intro e _
  have he (i : Fin 1000) :
      (G.edgeEquiv (e,i)).val = s(G.vertex e i.val,G.vertex e (i.val+1)) := rfl
  simp only [weights,Equiv.symm_apply_apply,he,edgeDifference_mk]
  unfold Path.energy
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => 1 / Path.resistance i *
    (f (G.vertex e i) - f (G.vertex e (i+1)))^2)]
  apply sum_congr rfl
  intro j _
  unfold Network.path Path.step
  ring

theorem expanded_connected (G : Network V E) [Nonempty V] (hc : G.Cubic) (hg : G.BaseGap) :
    G.graph.Connected := by
  classical
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G := G.graph)).mpr
  let u : VertexOf V E := .inl (Classical.choice (inferInstance : Nonempty V))
  refine ⟨u,?_⟩
  intro v
  by_contra huv
  let f (i : VertexOf V E) : ℝ := if G.graph.Reachable u i then 0 else 1
  have he (e : E) (j : ℕ) (hj : j < 1000) :
      G.graph.Adj (G.vertex e j) (G.vertex e (j+1)) := by
    rw [← SimpleGraph.mem_edgeSet,G.edgeSet_exact]
    exact ⟨(e,⟨j,hj⟩),rfl⟩
  have hf : G.energy f = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    apply Finset.sum_eq_zero
    intro j hj
    have h := (he e j (mem_range.mp hj)).reachable
    have hx : G.graph.Reachable u (G.vertex e j) ↔ G.graph.Reachable u (G.vertex e (j+1)) :=
      ⟨fun a => a.trans h,fun b => b.trans h.symm⟩
    simp [Path.step,Network.path,f,hx]
  have hp : f u ≠ f v := by simp [f,huv]
  have hk := cliqueForm_pos hp
  have hl := (G.scaled_clique hc hg f).1
  rw [hf,mul_zero] at hl
  exact (not_le_of_gt hk) hl

noncomputable def scaledWeights (G : Network V E) (e : G.graph.edgeSet) : ℝ :=
  (8948000 : ℝ) * (Fintype.card (VertexOf V E) : ℝ) * G.weights e

theorem scaled_weights_pos (G : Network V E) [Nonempty V] (e : G.graph.edgeSet) :
    0 < G.scaledWeights e := by
  unfold scaledWeights
  have hn : (0 : ℝ) < Fintype.card (VertexOf V E) := Nat.cast_pos.mpr Fintype.card_pos
  exact mul_pos (mul_pos (by norm_num) hn) (G.weights_pos e)

theorem scales_to_clique (G : Network V E) [Nonempty V] (hc : G.Cubic) (hg : G.BaseGap) :
    Approximates G.graph G.scaledWeights 35792000 := by
  intro f
  have he :
      weightedForm G.graph G.scaledWeights f =
        (8948000 : ℝ) * (Fintype.card (VertexOf V E) : ℝ) * weightedForm G.graph G.weights f := by
    unfold weightedForm scaledWeights
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    ring
  rw [he,G.eq_energy]
  exact G.scaled_clique hc hg f

end Network

/-- This reduces the full asymptotic negation to the named base-family
hypothesis, without claiming in Lean that the base family exists. -/
theorem conditional_fixed_degree_false (hbase : UnboundedBaseFamily) :
    ¬ FixedDegreeConjecture := by
  intro hc
  obtain ⟨m,hm⟩ := hc (6000/2999) (by norm_num) 35792000 strict_ratio
  obtain ⟨n,k,G,hcard,hdeg,hgap⟩ := hbase m
  have hs : m ≤ Fintype.card (VertexOf (Fin (n+1)) (Fin k)) := by
    rw [vertex_count,Fintype.card_fin,Fintype.card_fin]
    omega
  exact hm _ G.graph G.scaledWeights hs (G.expanded_connected hdeg hgap)
    (G.scaled_weights_pos) (G.ordinary_average_degree hdeg) (G.scales_to_clique hdeg hgap)

#print axioms conditional_fixed_degree_false

end FixedDegree
