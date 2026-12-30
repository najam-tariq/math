import NT.NetworkScience.DeletionOrdering.PositiveGaps
import NT.NetworkScience.DeletionOrdering.FiniteCuts

open Finset Filter
open scoped BigOperators Topology Classical

namespace Newman
noncomputable section

namespace FiniteAverage

lemma mean_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B→ℝ) :
    mean (fun a => f (e a)) = mean f := by
  unfold mean
  rw [e.sum_comp,Fintype.card_congr e]

lemma mean_retention_swap {A V : Type*} [Fintype A] [Fintype V] [DecidableEq V]
    (s : V→ℝ) (f : A→(V→Bool)→ℝ) :
    mean (fun a => Retention.average s ∅ (f a)) =
      Retention.average s ∅ (fun χ => mean (fun a => f a χ)) := by
  unfold mean Retention.average
  simp only [← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]

end FiniteAverage

namespace Pairing
open Match

def positiveScale (plus : Bool) (q n : ℕ) : ℝ :=
  positiveEta plus*(diagonalRate plus (superType plus):ℝ)*(n:ℝ)/(16*(q:ℝ))

def positiveVertexFraction (plus : Bool) (q : ℕ) : ℝ :=
  positiveEta plus*(diagonalRate plus (superType plus):ℝ)/(16*(q:ℝ)*30*178000)

def positiveFailureProbability (plus : Bool) (n : ℕ) (ε : ℝ) : ℝ :=
  FiniteAverage.mean (fun p : Full (stubColor (n := n)) (poolCounts plus n) =>
    Retention.average (fun v : Vertex n => (positiveRetention plus v.1:ℝ)) ∅
      (fun χ => if FiniteGraph.hasLinearComponent (retainedGraph p χ) ε then 0 else 1))

lemma positiveScale_failure (plus : Bool) (q n : ℕ)
    (p : Full (stubColor (n := n)) (poolCounts plus n)) (χ : Vertex n→Bool) :
    scaledFailure p χ (positiveScale plus q n) =
      (if FiniteGraph.hasLinearComponent (retainedGraph p χ) (positiveVertexFraction plus q) then 0 else 1) := by
  unfold scaledFailure FiniteGraph.hasLinearComponent
  have he : positiveScale plus q n =
      30*(positiveVertexFraction plus q*(Fintype.card (Vertex n):ℝ)) := by
    unfold positiveScale positiveVertexFraction
    rw [vertex_card,Nat.cast_mul,Nat.cast_ofNat]
    by_cases hz : (q:ℝ)=0
    · simp [hz]
    · field_simp <;> ring
  rw [he]
  congr 1
  apply propext
  constructor
  · rintro ⟨v,h⟩
    exact ⟨v,(mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<30)).mp h⟩
  · rintro ⟨v,h⟩
    exact ⟨v,mul_le_mul_of_nonneg_left h (by norm_num)⟩

lemma positiveFailureProbability_eq_scaled (plus : Bool) (q n : ℕ) :
    positiveFailureProbability plus n (positiveVertexFraction plus q) =
      FiniteAverage.mean (fun p : Full (stubColor (n := n)) (poolCounts plus n) =>
        Retention.average (fun v : Vertex n => (positiveRetention plus v.1:ℝ)) ∅
          (fun χ => scaledFailure p χ (positiveScale plus q n))) := by
  unfold positiveFailureProbability
  apply congrArg FiniteAverage.mean
  funext p
  apply congrArg (Retention.average (fun v : Vertex n => (positiveRetention plus v.1:ℝ)) ∅)
  funext χ
  exact (positiveScale_failure plus q n p χ).symm

/-- Averaging first over matchings with the same internal stub set gives
the conditional estimate for every fixed pattern of deletion flags. -/
theorem positive_fixed_flags_bound (plus : Bool) {n q : ℕ} (hn : 0<n)
    (hq : 2 ≤ q) (hs : (4:ℝ)*5^2 ≤ positiveEta plus*q)
    (hsize : 2*q ≤ diagonalRate plus (superType plus)*n)
    (hk : 10<positiveScale plus q n) (χ : Vertex n→Bool) :
    FiniteAverage.mean (fun p : Full (stubColor (n := n)) (poolCounts plus n) =>
        scaledFailure p χ (positiveScale plus q n)) ≤ FiniteAverage.mean (fun p : Full (stubColor (n := n)) (poolCounts plus n) =>
        stubGapFailure plus n (internal p (superType plus)) χ) +
          Real.exp (-OneType.giantTilt 5 (positiveEta plus)*positiveScale plus q n) := by
  classical
  let i := superType plus
  let K := positiveScale plus q n
  let e := Real.exp (-OneType.giantTilt 5 (positiveEta plus)*K)
  let key (p : Full (stubColor (n := n)) (poolCounts plus n)) := internal p i
  change FiniteAverage.mean (fun p => scaledFailure p χ K) ≤
    FiniteAverage.mean (fun p => stubGapFailure plus n (key p) χ)+e
  rw [← FiniteAverage.mean_const (A := Full (stubColor (n := n)) (poolCounts plus n)) e,
    ← FiniteAverage.mean_add]
  refine FiniteAverage.mean_le_by_fibers key (fun p => scaledFailure p χ K)
    (fun S => stubGapFailure plus n S χ+e) ?_
  intro S hS
  letI : Nonempty (GivenInternal (stubColor (n := n)) (poolCounts plus n) i S) :=
    ⟨Classical.choice hS⟩
  let p : GivenInternal (stubColor (n := n)) (poolCounts plus n) i S := Classical.choice inferInstance
  have hc : S.card=diagonalRate plus i*n := by
    rw [← poolDiagonal_rate]
    exact p.2.symm ▸ internal_card p.1 i
  have hK : K=positiveEta plus*(S.card:ℝ)/(16*(q:ℝ)) := by
    unfold K positiveScale
    rw [hc,Nat.cast_mul,mul_assoc]
  letI : Nonempty (↥S) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,hc]
    exact Nat.mul_pos (diagonalRate_pos plus i) hn)
  let equiv : {x // key x=S} ≃ GivenInternal (stubColor (n := n)) (poolCounts plus n) i S :=
    Equiv.refl _
  change FiniteAverage.mean (fun x : {x // key x=S} => scaledFailure (equiv x).1 χ K) ≤ _
  rw [FiniteAverage.mean_equiv equiv (fun q => scaledFailure q.1 χ K)]
  have hh := conditional_scaled_failure (M := poolCounts plus n) (i := i) (S := S) χ (positiveEta plus) (positiveEta_pos plus) q hq hs
    (hc.symm ▸ hsize) (hK ▸ hk)
  change _ ≤ stubGapFailure plus n S χ+e
  rw [← hK] at hh
  exact hh

set_option maxHeartbeats 1500000 in
/-- Both explicit supercritical cuts have a giant with probability
tending to one in the exact prescribed-table finite model under
independent site retention. The fraction refers to all original
vertices, including the deleted ones. -/
theorem exact_supercritical_giant (plus : Bool) :
    ∃ ε>0, Tendsto (fun n : ℕ => positiveFailureProbability plus (n+1) ε) atTop (𝓝 0) := by
  let eta := positiveEta plus
  have heta : 0<eta := positiveEta_pos plus
  obtain ⟨q,hq⟩ := exists_nat_gt (max (2:ℝ) ((4:ℝ)*5^2/eta))
  have hq₂ : 2 ≤ q := Nat.cast_le.mp ((le_max_left _ _).trans hq.le)
  have hq₀ : 0<q := by omega
  have hs : (4:ℝ)*5^2 ≤ eta*q := by
    have hh := (div_le_iff₀ heta).1 ((le_max_right _ _).trans hq.le)
    linarith only [hh]
  let ε := positiveVertexFraction plus q
  have hdiag : 0<diagonalRate plus (superType plus) := diagonalRate_pos plus _
  have hε : 0<ε := by
    unfold ε positiveVertexFraction
    exact div_pos (mul_pos heta (Nat.cast_pos.mpr hdiag)) (by positivity)
  refine ⟨ε,hε,?_⟩
  have hn : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hK : Tendsto (fun n : ℕ => positiveScale plus q (n+1)) atTop atTop := by
    have hr : 0<eta*(diagonalRate plus (superType plus):ℝ)/(16*(q:ℝ)) := by positivity
    have hh := hn.const_mul_atTop hr
    exact hh.congr' (Eventually.of_forall fun n => by unfold positiveScale eta; ring)
  have hExp : Tendsto (fun n : ℕ =>
    Real.exp (-OneType.giantTilt 5 eta*positiveScale plus q (n+1))) atTop (𝓝 0) := by
    have hp := OneType.giantTilt_pos 5 heta
    have hNeg := (tendsto_neg_atTop_atBot (G := ℝ)).comp (hK.const_mul_atTop hp)
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_atBot.comp hNeg
  have hzero := (gap_failure_tendsto plus).add hExp
  rw [add_zero] at hzero
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hzero
  · unfold positiveFailureProbability
    exact div_nonneg (Finset.sum_nonneg fun p _ => by
      apply Finset.sum_nonneg
      intro χ _
      exact mul_nonneg (Retention.weight_nonneg _ _ _ (fun v => (positiveRetention plus v.1).2.1)
        (fun v => (positiveRetention plus v.1).2.2)) (by
        change 0 ≤ (if FiniteGraph.hasLinearComponent (retainedGraph p χ) ε then (0:ℝ) else 1)
        split_ifs <;> norm_num)) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (2*q),hK.eventually (eventually_gt_atTop (10:ℝ))] with n hnq hlarge
    have hsz : 2*q ≤ diagonalRate plus (superType plus)*(n+1) :=
      (hnq.trans (Nat.le_succ _)).trans (by simpa using Nat.mul_le_mul_right (n+1) hdiag)
    change positiveFailureProbability plus (n+1) (positiveVertexFraction plus q) ≤ _
    rw [positiveFailureProbability_eq_scaled]
    rw [FiniteAverage.mean_retention_swap,FiniteAverage.mean_retention_swap,
      ← Retention.average_const (fun v : Vertex (n+1) => (positiveRetention plus v.1:ℝ)) ∅
        (Real.exp (-OneType.giantTilt 5 eta*positiveScale plus q (n+1))),← Retention.average_add]
    exact Retention.average_mono (fun v : Vertex (n+1) => (positiveRetention plus v.1:ℝ)) ∅
      (fun v => (positiveRetention plus v.1).2.1) (fun v => (positiveRetention plus v.1).2.2)
      (positive_fixed_flags_bound plus (Nat.succ_pos n) hq₂ hs hsz hlarge)

#print axioms positive_fixed_flags_bound
#print axioms exact_supercritical_giant

end Pairing
end
end Newman
