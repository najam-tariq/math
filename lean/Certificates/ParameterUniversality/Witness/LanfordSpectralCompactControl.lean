import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FeigenbaumTangency
open Set Filter Function
open scoped NNReal Topology
noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The strong/weak inequality gives coercivity up to
the weak projection for each scalar outside the strong
bound. -/
theorem norm_le_residual_add_weak {A : X →L[ℝ] X} {P : X →L[ℝ] Y} {a c l : ℝ}
    (h : ∀ x, ‖A x‖≤a*‖x‖+c*‖P x‖) (x : X) :
    (|l| - a)*‖x‖≤‖(A-l • ContinuousLinearMap.id ℝ X) x‖+c*‖P x‖ := by
  let U := A-l • ContinuousLinearMap.id ℝ X
  have hT : l • x=A x-U x := by
    change l • x=A x-(A x-l • x)
    abel
  have hB := norm_sub_le (A x) (U x)
  rw [←hT,norm_smul,Real.norm_eq_abs] at hB
  change (|l| - a)*‖x‖≤‖U x‖+c*‖P x‖
  linarith only [hB,h x]

def realJetEigenspace (A : X →ₗ[ℝ] X) (l : ℝ) : Submodule ℝ X :=
  LinearMap.ker (A-l • LinearMap.id)

/-- Compactness in the weaker norm excludes an infinite
dimensional eigenspace outside the strong bound. -/
theorem finiteDimensional_eigenspace_of_compact_weak {A : X →ₗ[ℝ] X} {P : X →ₗ[ℝ] Y}
    (hp : IsCompactOperator (P : X → Y)) (hPu : UniformContinuous P) {a c l : ℝ}
    (hc : 0≤c) (hl : a < |l|) (h : ∀ x, ‖A x‖≤a*‖x‖+c*‖P x‖) :
    FiniteDimensional ℝ (realJetEigenspace A l) := by
  let T := A-l • LinearMap.id
  let E := T.ker
  let Q := P.comp E.subtype
  let b : ℝ≥0 := ⟨c / (|l| - a),div_nonneg hc (sub_nonneg.mpr hl.le)⟩
  have hb (v : E) : ‖v‖≤(b:ℝ)*‖Q v‖ := by
    have hv : A (v:X)=l • (v:X) := by
      apply sub_eq_zero.mp
      exact v.property
    have hs := h (v:X)
    rw [hv,norm_smul,Real.norm_eq_abs] at hs
    have hS : |l| * ‖v‖≤a*‖v‖+c*‖Q v‖ := hs
    have hh : (|l| - a)*‖v‖≤c*‖Q v‖ := by linarith only [hS]
    change ‖v‖≤c / (|l| - a)*‖Q v‖
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hl),mul_comm ‖v‖]
    exact hh
  letI : IsUniformAddGroup E := E.toAddSubgroup.isUniformAddGroup
  have hAnti : AntilipschitzWith b Q := AntilipschitzWith.of_le_mul_dist (fun u v => by
    change dist (u:X) (v:X)≤(b:ℝ)*dist (Q u) (Q v)
    simpa only [dist_eq_norm,map_sub] using hb (u-v))
  have hU := hAnti.isUniformEmbedding (hPu.comp uniformContinuous_subtype_val)
  have hQ : IsCompactOperator (Q : E →Y) := hp.comp_clm E.subtypeL
  obtain ⟨K,hK,hKB⟩ := hQ.image_closedBall_subset_compact (1:ℝ)
  have hTB : TotallyBounded (Metric.closedBall (0:E) 1) :=
    (totallyBounded_image_iff hU.isUniformInducing).mp (hK.totallyBounded.subset hKB)
  have hF : FiniteDimensional ℝ E := FiniteDimensional.of_totallyBounded_nhds_zero ℝ
    (Metric.closedBall_mem_nhds 0 one_pos) hTB
  exact hF

/-- Outside the leading bound, a bounded approximate
eigenvector sequence has a strongly convergent subsequence.
Thus an approximate real eigenvalue there is an eigenvalue
when the approximate vectors are normalized. -/
theorem bounded_approx_eigenvectors_subseq_of_compact_weak [CompleteSpace X]
    {A : X →L[ℝ] X} {P : X →L[ℝ] Y} (hp : IsCompactOperator (P : X → Y))
    {a c l : ℝ} (hc : 0≤c) (hl : a < |l|) (h : ∀ x, ‖A x‖≤a*‖x‖+c*‖P x‖)
    {u : ℕ→X} {R : ℝ} (hu : ∀ n, ‖u n‖≤R)
    (hr : Tendsto (fun n => (A-l • ContinuousLinearMap.id ℝ X) (u n)) atTop (𝓝 0)) :
    ∃ (v : X) (s : ℕ→ℕ), StrictMono s ∧ Tendsto (u ∘ s) atTop (𝓝 v) ∧ A v=l • v := by
  let T := A-l • ContinuousLinearMap.id ℝ X
  let d := |l| - a
  have hd : 0<d := sub_pos.mpr hl
  obtain ⟨K,hK,hKsub⟩ := hp.image_closedBall_subset_compact R
  have hU (n : ℕ) : P (u n)∈K := hKsub
    ⟨u n,by simpa only [Metric.mem_closedBall,dist_zero_right] using hu n,rfl⟩
  obtain ⟨y,hy,s,hs,hPy⟩ := hK.isSeqCompact hU
  have hT0 : Tendsto (fun n => T (u (s n))) atTop (𝓝 0) := hr.comp hs.tendsto_atTop
  have hcT := hT0.cauchySeq
  have hcP := hPy.cauchySeq
  have hC : CauchySeq (u ∘ s) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hη : 0<d*ε/2 := by positivity
    have hκ : 0<d*ε/(2*(c+1)) := by positivity
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hcT (d*ε/2) hη
    obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hcP (d*ε/(2*(c+1))) hκ
    refine ⟨max N M,fun i hi j hj => ?_⟩
    have h1 := hN i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj)
    have h2 := hM i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
    have hD := norm_le_residual_add_weak (l:=l) h (u (s i)-u (s j))
    change d*‖u (s i)-u (s j)‖≤‖T (u (s i)-u (s j))‖+c*‖P (u (s i)-u (s j))‖ at hD
    rw [map_sub,map_sub,←dist_eq_norm,←dist_eq_norm,←dist_eq_norm] at hD
    change dist (P (u (s i))) (P (u (s j)))<d*ε/(2*(c+1)) at h2
    have heq : (c+1)*(d*ε/(2*(c+1)))=d*ε/2 := by
      have hcn : c+1≠0 := by linarith only [hc]
      field_simp
    have h3 := mul_le_mul_of_nonneg_right (show c≤c+1 by linarith)
      (dist_nonneg : 0≤dist (P (u (s i))) (P (u (s j))))
    have h4 := mul_lt_mul_of_pos_left h2 (show 0<c+1 by linarith only [hc])
    rw [heq] at h4
    change dist (u (s i)) (u (s j))<ε
    apply (mul_lt_mul_iff_of_pos_left hd).mp
    linarith only [h1,h3,h4,hD]
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hC
  have hz : T x=0 := tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp hx) hT0
  refine ⟨x,s,hs,hx,?_⟩
  change A x-l • x=0 at hz
  exact sub_eq_zero.mp hz

#print axioms bounded_approx_eigenvectors_subseq_of_compact_weak

#print axioms finiteDimensional_eigenspace_of_compact_weak
end
end FeigenbaumTangency
