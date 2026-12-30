import NT.NetworkScience.DeletionOrdering.SupercriticalFiniteCuts
import NT.NetworkScience.DeletionOrdering.MovingPositiveMargins
import NT.NetworkScience.DeletionOrdering.WeightedTransfer

open Set Filter Finset
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section
namespace Pairing
open Match

def positiveScaleFor (plus : Bool) (q : ℕ) (M : Counts) : ℝ :=
  positiveEta plus*(M (superType plus) (superType plus):ℝ)/(16*(q:ℝ))

theorem positive_fixed_flags_for_table (plus : Bool) {n q : ℕ} {M : Counts}
    [Nonempty (Full (stubColor (n := n)) M)] (hn : 0<n)
    (hq : 2 ≤ q) (hs : (4:ℝ)*5^2 ≤ positiveEta plus*q)
    (hsize : 2*q ≤ M (superType plus) (superType plus))
    (hk : 10<positiveScaleFor plus q M) (χ : Vertex n→Bool) :
    FiniteAverage.mean (fun p : Full (stubColor (n := n)) M =>
        scaledFailure p χ (positiveScaleFor plus q M)) ≤ FiniteAverage.mean (fun p : Full (stubColor (n := n)) M =>
        stubGapFailure plus n (internal p (superType plus)) χ) +
          Real.exp (-OneType.giantTilt 5 (positiveEta plus)*positiveScaleFor plus q M) := by
  classical
  let i := superType plus
  let K := positiveScaleFor plus q M
  let e := Real.exp (-OneType.giantTilt 5 (positiveEta plus)*K)
  let key (p : Full (stubColor (n := n)) M) := internal p i
  change FiniteAverage.mean (fun p => scaledFailure p χ K) ≤ FiniteAverage.mean (fun p => stubGapFailure plus n (key p) χ)+e
  rw [← FiniteAverage.mean_const (A := Full (stubColor (n := n)) M) e,
    ← FiniteAverage.mean_add]
  refine FiniteAverage.mean_le_by_fibers key (fun p => scaledFailure p χ K)
    (fun S => stubGapFailure plus n S χ+e) ?_
  intro S hS
  letI : Nonempty (GivenInternal (stubColor (n := n)) M i S) :=
    ⟨Classical.choice hS⟩
  let p : GivenInternal (stubColor (n := n)) M i S := Classical.choice inferInstance
  have hc : S.card=M i i := p.2.symm ▸ internal_card p.1 i
  have hK : K=positiveEta plus*(S.card:ℝ)/(16*(q:ℝ)) := by
    unfold K positiveScaleFor
    rw [hc]
  letI : Nonempty (↥S) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,hc]
    exact (show 0<2*q by omega).trans_le (show 2*q ≤ M i i from hsize))
  let equiv : {x // key x=S} ≃ GivenInternal (stubColor (n := n)) M i S :=
    Equiv.refl _
  change FiniteAverage.mean (fun x : {x // key x=S} => scaledFailure (equiv x).1 χ K) ≤ _
  rw [FiniteAverage.mean_equiv equiv (fun q => scaledFailure q.1 χ K)]
  have hh := conditional_scaled_failure (M := M) (i := i) (S := S) χ (positiveEta plus) (positiveEta_pos plus) q hq hs
    (hc.symm ▸ hsize) (hK ▸ hk)
  change _ ≤ stubGapFailure plus n S χ+e
  rw [← hK] at hh
  exact hh

def conditionalPositiveFailure (plus : Bool) (n : ℕ) (M : Counts) (ε : ℝ) : ℝ :=
  FiniteAverage.mean (fun p : Full (stubColor (n := n)) M =>
    Retention.average (fun v : Vertex n => (positiveRetention plus v.1:ℝ)) ∅
      (fun χ => if FiniteGraph.hasLinearComponent (retainedGraph p χ) ε then 0 else 1))

lemma conditionalPositive_nonneg (plus : Bool) (n : ℕ) (M : Counts) (ε : ℝ) :
    0 ≤ conditionalPositiveFailure plus n M ε := by
  unfold conditionalPositiveFailure FiniteAverage.mean Retention.average
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro p _
  apply Finset.sum_nonneg
  intro χ _
  apply mul_nonneg (Retention.weight_nonneg (fun v : Vertex n => (positiveRetention plus v.1:ℝ)) ∅ χ
    (fun v => (positiveRetention plus v.1).2.1) (fun v => (positiveRetention plus v.1).2.2))
  change 0 ≤ (if FiniteGraph.hasLinearComponent (retainedGraph p χ) ε then (0:ℝ) else 1)
  split_ifs <;> norm_num

lemma conditionalPositive_le_one (plus : Bool) (n : ℕ) (M : Counts) (ε : ℝ)
    [Nonempty (Full (stubColor (n := n)) M)] : conditionalPositiveFailure plus n M ε ≤ 1 := by
  unfold conditionalPositiveFailure
  refine (FiniteAverage.mean_le _ (fun _ : Full (stubColor (n := n)) M => (1:ℝ)) ?_).trans_eq
    (FiniteAverage.mean_const 1)
  intro p
  refine (Retention.average_mono (fun v : Vertex n => (positiveRetention plus v.1:ℝ)) ∅
    (fun v => (positiveRetention plus v.1).2.1) (fun v => (positiveRetention plus v.1).2.2)
    (g := fun _ => (1:ℝ)) ?_).trans_eq (Retention.average_const _ _ _)
  intro χ
  change (if FiniteGraph.hasLinearComponent (retainedGraph p χ) ε then (0:ℝ) else 1) ≤ 1
  split_ifs <;> norm_num

lemma moving_diagonal_rate (plus : Bool) (size : ℕ → ℕ) (M : ℕ → Counts)
    (hNear : Tendsto (fun n => ‖normalizedIncidence (M n) (Fintype.card (Stub (size n+1))) -
      (fun z => endpointTable plus z.1 z.2)‖) atTop (𝓝 0)) :
    Tendsto (fun n => (M n (superType plus) (superType plus):ℝ)/((size n+1:ℕ):ℝ))
      atTop (𝓝 (diagonalRate plus (superType plus):ℝ)) := by
  let i := superType plus
  let E := endpointTable plus i i
  let x (n : ℕ) := normalizedIncidence (M n) (Fintype.card (Stub (size n+1))) (i,i)
  have hd : Tendsto (fun n => x n-E) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => by
      have hh := norm_le_pi_norm (normalizedIncidence (M n) (Fintype.card (Stub (size n+1))) -
        (fun z => endpointTable plus z.1 z.2)) (i,i)
      simpa only [Real.norm_eq_abs,Pi.sub_apply,x,E] using hh) hNear
  have hx : Tendsto x atTop (𝓝 E) := by
    simpa only [sub_add_cancel,zero_add] using hd.add_const E
  have he : 300000*E=(diagonalRate plus i:ℝ) := by
    have hh := pool_ratio plus (show (1:ℕ) ≠ 0 by decide) i i
    change (diagonalRate plus i:ℝ)/((300000*1:ℕ):ℝ)=E at hh
    norm_num at hh
    have he := (div_eq_iff (by norm_num : (300000:ℝ) ≠ 0)).mp hh
    linarith only [he]
  have hr := hx.const_mul (300000:ℝ)
  rw [he] at hr
  apply hr.congr'
  exact Eventually.of_forall fun n => by
    have hn : ((size n+1:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    change 300000*normalizedIncidence (M n) (Fintype.card (Stub (size n+1))) (i,i) =
      (M n i i:ℝ)/((size n+1:ℕ):ℝ)
    unfold normalizedIncidence
    rw [stub_population_card,Nat.cast_mul,Nat.cast_ofNat]
    field_simp <;> ring

set_option maxHeartbeats 2000000 in
/-- Both supercritical phase tests are stable along any sequence of
feasible incidence tables approaching the corresponding endpoint.
The giant fraction is fixed before the table sequence is chosen. -/
theorem moving_positive_cut (plus : Bool) (q : ℕ) (hq : 2 ≤ q)
    (hs : (4:ℝ)*5^2 ≤ positiveEta plus*q)
    (size : ℕ → ℕ) (M : ℕ → Counts) [∀ n, Nonempty (Full (stubColor (n := size n+1)) (M n))]
    (hsize : Tendsto (fun n => ((size n+1:ℕ):ℝ)) atTop atTop)
    (hK : Tendsto (fun n => (M n (superType plus) (superType plus):ℝ)/((size n+1:ℕ):ℝ))
      atTop (𝓝 (diagonalRate plus (superType plus):ℝ))) :
    Tendsto (fun n => conditionalPositiveFailure plus (size n+1) (M n) (positiveVertexFraction plus q/2))
      atTop (𝓝 0) := by
  let i := superType plus
  let η := positiveEta plus
  let L := (diagonalRate plus i:ℝ)
  let ε := positiveVertexFraction plus q/2
  have hη := positiveEta_pos plus
  have hL : 0<L := Nat.cast_pos.mpr (diagonalRate_pos plus i)
  have hq₀ : 0<q := by omega
  have hdiag : Tendsto (fun n => (M n i i:ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro t
    obtain ⟨r,hr⟩ := exists_nat_gt t
    filter_upwards [SubsetSample.eventually_le_of_ratio_size_pos (fun n => size n+1) (fun n => M n i i)
      L hL hsize hK r] with n hn
    exact hr.le.trans (Nat.cast_le.mpr hn)
  have hScale : Tendsto (fun n => positiveScaleFor plus q (M n)) atTop atTop := by
    have hh := hdiag.const_mul_atTop (show 0<η/(16*(q:ℝ)) by positivity)
    exact hh.congr' (Eventually.of_forall fun n => by unfold positiveScaleFor η i; ring)
  have hExp : Tendsto (fun n => Real.exp (-OneType.giantTilt 5 η*positiveScaleFor plus q (M n)))
      atTop (𝓝 0) := by
    have hh := hScale.const_mul_atTop (OneType.giantTilt_pos 5 hη)
    have hh' := (tendsto_neg_atTop_atBot (G := ℝ)).comp hh
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_atBot.comp hh'
  have hzero := (moving_gap_failure plus size M hsize hK).add hExp
  rw [add_zero] at hzero
  refine squeeze_zero' (Eventually.of_forall fun n => conditionalPositive_nonneg _ _ _ _) ?_ hzero
  filter_upwards [hScale.eventually (eventually_gt_atTop (10:ℝ)),
    hdiag.eventually (eventually_ge_atTop ((2*q:ℕ):ℝ)),
    (tendsto_order.1 hK).1 (L/2) (by linarith)] with n hlarge hnr hclose
  have hsz : 2*q ≤ M n i i := Nat.cast_le.mp hnr
  have hsize₀ : 0<((size n+1:ℕ):ℝ) := by positivity
  have hclose' : (L/2)*((size n+1:ℕ):ℝ) ≤ (M n i i:ℝ) :=
    ((lt_div_iff₀ hsize₀).mp hclose).le
  have hKrel : 30*(ε*(Fintype.card (Vertex (size n+1)):ℝ)) ≤ positiveScaleFor plus q (M n) := by
    rw [vertex_card,Nat.cast_mul,Nat.cast_ofNat]
    have he : 30*(ε*((178000:ℝ)*((size n+1:ℕ):ℝ))) =
        η*((L/2)*((size n+1:ℕ):ℝ))/(16*(q:ℝ)) := by
      unfold ε positiveVertexFraction η L i
      ring
    rw [he]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hclose' hη.le) (by positivity)
  have hc : conditionalPositiveFailure plus (size n+1) (M n) ε ≤ FiniteAverage.mean (fun p : Full (stubColor (n := size n+1)) (M n) =>
        Retention.average (fun v => (positiveRetention plus v.1:ℝ)) ∅
          (fun χ => scaledFailure p χ (positiveScaleFor plus q (M n)))) := by
    unfold conditionalPositiveFailure
    apply FiniteAverage.mean_le
    intro p
    apply Retention.average_mono (fun v : Vertex (size n+1) => (positiveRetention plus v.1:ℝ)) ∅
      (fun v => (positiveRetention plus v.1).2.1) (fun v => (positiveRetention plus v.1).2.2)
    intro χ
    change (if FiniteGraph.hasLinearComponent (retainedGraph p χ) ε then (0:ℝ) else 1) ≤ _
    unfold scaledFailure
    by_cases h : ∃ v, positiveScaleFor plus q (M n) ≤ 30*((FiniteGraph.component (retainedGraph p χ) v).card:ℝ)
    · obtain ⟨v,hv⟩ := h
      have hlin : FiniteGraph.hasLinearComponent (retainedGraph p χ) ε :=
        ⟨v,(mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<30)).mp (by
          simpa only [mul_comm 30] using hKrel.trans hv)⟩
      rw [if_pos hlin,if_pos ⟨v,hv⟩]
    · rw [if_neg h]; split_ifs <;> norm_num
  refine hc.trans ?_
  rw [FiniteAverage.mean_retention_swap,FiniteAverage.mean_retention_swap,
    ← Retention.average_const (fun v : Vertex (size n+1) => (positiveRetention plus v.1:ℝ)) ∅
      (Real.exp (-OneType.giantTilt 5 η*positiveScaleFor plus q (M n))),← Retention.average_add]
  exact Retention.average_mono (fun v : Vertex (size n+1) => (positiveRetention plus v.1:ℝ)) ∅
    (fun v => (positiveRetention plus v.1).2.1) (fun v => (positiveRetention plus v.1).2.2)
    (positive_fixed_flags_for_table plus (Nat.succ_pos _) hq hs hsz hlarge)

/-- Both positive cuts have a linear component with probability
tending to one under Newman's Eq. (29) weighted matching law. -/
theorem weighted_supercritical_giant (plus : Bool) :
    ∃ ε>0, Tendsto (fun n : ℕ =>
      weightedTableMean (stubColor (n := n+1)) (endpointTable plus)
        (fun M => conditionalPositiveFailure plus (n+1) M ε)) atTop (𝓝 0) := by
  let η := positiveEta plus
  have heta := positiveEta_pos plus
  obtain ⟨q,hq⟩ := exists_nat_gt (max (2:ℝ) ((4:ℝ)*5^2/η))
  have hq₂ : 2 ≤ q := Nat.cast_le.mp ((le_max_left _ _).trans hq.le)
  have hq₀ : 0<q := by omega
  have hs : (4:ℝ)*5^2 ≤ η*q := by
    have hh := (div_le_iff₀ heta).1 ((le_max_right _ _).trans hq.le)
    linarith only [hh]
  let ε := positiveVertexFraction plus q/2
  have hε : 0<ε := by
    unfold ε positiveVertexFraction
    exact div_pos (div_pos (mul_pos heta (Nat.cast_pos.mpr (diagonalRate_pos plus _))) (by positivity))
      (by norm_num)
  refine ⟨ε,hε,?_⟩
  apply weighted_phase_transfer_sequential plus
  · intro n M _
    exact conditionalPositive_nonneg _ _ _ _
  · intro n M hm
    letI := feasible_nonempty _ hm
    exact conditionalPositive_le_one _ _ _ _
  · intro size M hsizes hM hNear
    letI (n : ℕ) := feasible_nonempty _ (hM n)
    have hn : Tendsto (fun n => ((size n+1:ℕ):ℝ)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).comp hsizes
    exact moving_positive_cut plus q hq₂ hs size M hn (moving_diagonal_rate plus size M hNear)

#print axioms weighted_supercritical_giant

end Pairing
end
end Newman
