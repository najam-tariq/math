import NT.DynamicalSystems.BasinCrisis.CenterBlockProducts

namespace BasinCrisis

open Set Function Filter Real
open scoped Topology BoundedContinuousFunction

noncomputable section

variable {X Z I : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- For a sequence of continuous derivative blocks, vanishing
horizontal cross coupling forces the exact center fields on
the invariant graphs to converge to the reference center field.
Only the ordinary center block is needed in the limiting field. -/
theorem dominated_center_fields_converge
    (F : I→X→X) (a : I→X→ℝ) (b : I→X→Z→L[ℝ] ℝ) (c : I→X→Z)
    (d : I→C(X,Z→L[ℝ] Z)) (d₀ : C(X,Z→L[ℝ] Z))
    (hF : ∀ i, Continuous (F i)) (haC : ∀ i, Continuous (a i))
    (hbC : ∀ i, Continuous (b i)) (hcC : ∀ i, Continuous (c i))
    {B : ℝ} (hB : 0≤B) (ρ : I→ℝ) (hρ : ∀ i, 0≤ρ i) (hρB : ∀ i, ρ i≤B)
    (ha : ∀ i x, 8*(B+1)≤a i x) (hb : ∀ i x, ‖b i x‖≤ρ i)
    (hc : ∀ i x, ‖c i x‖≤B) (hd : ∀ i x, ‖d i x‖≤B)
    {l : Filter I} (hρ₀ : Tendsto ρ l (𝓝 0)) (hd₀ : Tendsto d l (𝓝 d₀)) :
    ∃ slope : I→X→ᵇ (Z→L[ℝ] ℝ), ∃ A : I→C(X,Z→L[ℝ] Z),
      (∀ i, ‖slope i‖≤1 ∧ ‖slope i‖≤2*ρ i) ∧
      (∀ i x, a i x • slope i x+b i x=(slope i (F i x)).comp (A i x)) ∧
      (∀ i x, A i x=centerForwardBlock (c i x) (d i x) (slope i x)) ∧
      Tendsto A l (𝓝 d₀) := by
  have hExists (i : I) := exists_dominated_center_graph (F i) (hF i) (a i) (b i) (c i) (d i)
    (haC i) (hbC i) (hcC i) (d i).continuous hB (hρ i) (hρB i) (ha i) (hb i) (hc i) (hd i)
  choose s hs hs' hEq using hExists
  have hCont (i : I) : Continuous (fun x => centerForwardBlock (c i x) (d i x) (s i x)) := by
    have h := ((ContinuousLinearMap.smulRightL ℝ Z Z).continuous.comp (s i).continuous).clm_apply (hcC i)
    exact (d i).continuous.add h
  let A (i : I) : C(X,Z→L[ℝ] Z) := ⟨fun x => centerForwardBlock (c i x) (d i x) (s i x),hCont i⟩
  refine ⟨s,A,fun i => ⟨hs i,hs' i⟩,hEq,fun _ _ => rfl,?_⟩
  let E := ContinuousMap.equivBoundedOfCompact X (Z→L[ℝ] Z)
  have hE := (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact X (Z→L[ℝ] Z)).isUniformInducing.isInducing
  apply hE.tendsto_nhds_iff.2
  change Tendsto (fun i => E (A i)) l (𝓝 (E d₀))
  have hdE : Tendsto (fun i => E (d i)) l (𝓝 (E d₀)) := hE.continuous.continuousAt.tendsto.comp hd₀
  have hBound (i : I) : dist (E (A i)) (E (d i))≤2*ρ i*B := by
    apply (BoundedContinuousFunction.dist_le (by have := hρ i; positivity)).2
    intro x
    change dist (A i x) (d i x)≤2*ρ i*B
    rw [dist_eq_norm]
    exact (centerForwardBlock_norm_sub (c i x) (d i x) (s i x)).trans
      (mul_le_mul ((s i).norm_coe_le_norm x |>.trans (hs' i)) (hc i x) (norm_nonneg _) (by have := hρ i; positivity))
  have hLim : Tendsto (fun i => dist (E (A i)) (E (d i))) l (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) hBound (by
      simpa only [mul_zero,zero_mul] using ((hρ₀.const_mul (2:ℝ)).mul_const B))
  exact hdE.congr_dist (by simpa only [dist_comm] using hLim)

/-- A uniform positive lower bound on the reference field
persists, with any smaller bound, along compact-open convergence.
The approximating fields also have a common eventual upper bound. -/
theorem center_field_bounds_eventually
    {l : Filter I} {A : I→C(X,Z→L[ℝ] Z)} {A₀ : C(X,Z→L[ℝ] Z)}
    (hA : Tendsto A l (𝓝 A₀)) {r r₀ : ℝ} (hr : r<r₀)
    (h₀ : ∀ x v, r₀*‖v‖≤‖A₀ x v‖) :
    ∃ M : ℝ, 1≤M ∧
      (∀ᶠ i in l, ∀ x v, r*‖v‖≤‖A i x v‖) ∧
      (∀ᶠ i in l, ∀ x, ‖A i x‖≤M) := by
  let E := ContinuousMap.equivBoundedOfCompact X (Z→L[ℝ] Z)
  let ε := r₀-r
  have hε : 0 < ε := sub_pos.mpr hr
  have hE := (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact X (Z→L[ℝ] Z)).isUniformInducing.isInducing
  have H := Metric.tendsto_nhds.mp (hE.continuous.continuousAt.tendsto.comp hA) ε hε
  have hNear {i : I} (hi : dist (E (A i)) (E A₀)<ε) (x : X) : ‖A i x-A₀ x‖≤ε := by
    have h := (BoundedContinuousFunction.dist_coe_le_dist (f:=E (A i)) (g:=E A₀) x).trans hi.le
    change dist (A i x) (A₀ x)≤ε at h
    rwa [dist_eq_norm] at h
  refine ⟨max 1 (ε+‖E A₀‖),le_max_left _ _,?_,?_⟩
  · filter_upwards [H] with i hi
    intro x v
    have ha := (A i x-A₀ x).le_opNorm v
    have hb : ‖(A₀ x-A i x) v‖≤ε*‖v‖ := by
      have he : (A₀ x-A i x) v=-((A i x-A₀ x) v) := by simp
      rw [he,norm_neg]
      exact ha.trans (mul_le_mul_of_nonneg_right (hNear hi x) (norm_nonneg _))
    have he : A₀ x v=(A₀ x-A i x) v+A i x v := by simp
    have hc := (h₀ x v).trans (he ▸ norm_add_le ((A₀ x-A i x) v) (A i x v))
    dsimp only [ε] at hb
    nlinarith only [hc,hb]
  · filter_upwards [H] with i hi
    intro x
    have he : A i x=(A i x-A₀ x)+A₀ x := by abel
    calc
      ‖A i x‖ = ‖(A i x-A₀ x)+A₀ x‖ := congrArg norm he
      _ ≤ ‖A i x-A₀ x‖+‖A₀ x‖ := norm_add_le _ _
      _ ≤ ε+‖E A₀‖ := add_le_add (hNear hi x) ((E A₀).norm_coe_le_norm x)
      _ ≤ _ := le_max_right _ _

#print axioms center_field_bounds_eventually
#print axioms dominated_center_fields_converge

end
end BasinCrisis
