import NT.QuantumInformation.LocalRanks.SeparableCompact
import NT.QuantumInformation.LocalRanks.PPTProbability

open Finset Set Matrix MeasureTheory Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder Topology
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

variable {A D : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D] [Nonempty D]

private theorem traceNorm_zero_matrix (M : DensityMatrix A D) (h : traceNorm M=0) : M=0 := by
  let c : ℝ := 1+‖Mᴴ‖
  let W : DensityMatrix A D := ((c:ℂ)⁻¹) • Mᴴ
  have hc : 0<c := by unfold c; positivity
  have hW : ‖W‖≤1 := by
    unfold W
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    rw [← div_eq_inv_mul]
    exact (div_le_one₀ hc).mpr (by unfold c; linarith only [])
  have hw := (traceNorm_le_iff M 0).mp h.le W hW
  have hn : (W*M).trace=0 := norm_eq_zero.mp (le_antisymm hw (norm_nonneg _))
  change (((c:ℂ)⁻¹ • Mᴴ)*M).trace=0 at hn
  rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul] at hn
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      ((mul_eq_zero.mp hn).resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')))

theorem traceNorm_continuous_densityMatrix :
    Continuous (traceNorm (I:=A×D)) := by
  rw [continuous_iff_continuousAt]
  intro M
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh : Continuous fun N : DensityMatrix A D => hs (N-M)*hs (1:DensityMatrix A D) :=
    (continuous_hs_of_matrix (continuous_id.sub continuous_const)).mul continuous_const
  have h0 : Tendsto (fun N : DensityMatrix A D => hs (N-M)*hs (1:DensityMatrix A D)) (𝓝 M) (𝓝 0) := by
    simpa only [sub_self,hs,Matrix.zero_apply,norm_zero,zero_pow (by decide : 2≠0),
        Finset.sum_const_zero,Real.sqrt_zero,zero_mul] using hh.continuousAt.tendsto (x:=M)
  refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) h0
  rw [Real.dist_eq]
  have hT : |traceNorm N-traceNorm M|≤traceNorm (N-M) := by
    have h₁ : traceNorm N≤traceNorm (N-M)+traceNorm M := by
      nth_rw 1 [← sub_add_cancel N M]
      exact traceNorm_add_le _ _
    have h₂ : traceNorm M≤traceNorm (N-M)+traceNorm N := by
      nth_rw 1 [← sub_add_cancel M N]
      exact (traceNorm_add_le _ _).trans_eq (by rw [traceNorm_sub_symm M N])
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂]
  exact hT.trans (by simpa only [Matrix.mul_one] using traceNorm_mul_le_hs (N-M) (1:DensityMatrix A D))

/-- The zero-distance event in the upper-bound proof is exactly the
closed convex set of separable states. -/
theorem sepDistance_eq_zero_iff (M : DensityMatrix A D) :
    sepDistance M=0 ↔ M∈separableDensities := by
  constructor
  · intro h
    have hc : Continuous (fun σ : DensityMatrix A D => traceNorm (M-σ)) :=
      traceNorm_continuous_densityMatrix.comp (continuous_const.sub continuous_id)
    obtain ⟨σ,hσ,hmin⟩ := separableDensities_compact.exists_isMinOn separable_nonempty hc.continuousOn
    have ht : traceNorm (M-σ)≤sepDistance M :=
      sepDistance_lower _ fun _ hy => hmin hy
    rw [h] at ht
    have hzero := traceNorm_zero_matrix _ (le_antisymm ht (traceNorm_nonneg _))
    exact (sub_eq_zero.mp hzero).symm ▸ hσ
  · exact sepDistance_eq_zero_on_separable M

theorem posSemidefinite_isClosed {I : Type*} [Fintype I] [DecidableEq I] :
    IsClosed {M : Matrix I I ℂ | M.PosSemidef} := by
  let H := {M : Matrix I I ℂ | Mᴴ=M}
  let Q (v : I→ℂ) := {M : Matrix I I ℂ | 0≤star v ⬝ᵥ (M *ᵥ v)}
  have he : {M : Matrix I I ℂ | M.PosSemidef}=H∩⋂ v,Q v := by
    ext M
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,H,Q,
      Matrix.posSemidef_iff_dotProduct_mulVec,Matrix.IsHermitian]
  rw [he]
  have hH : IsClosed H := isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id
  refine hH.inter (isClosed_iInter (fun v => ?_))
  have hv : Continuous (fun M : Matrix I I ℂ => star v ⬝ᵥ (M *ᵥ v)) := by
    unfold dotProduct
    exact continuous_finset_sum _ fun i _ => continuous_const.mul
      ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const))
  have hQ : Q v={M | 0≤(star v ⬝ᵥ (M *ᵥ v)).re}∩{M | 0=(star v ⬝ᵥ (M *ᵥ v)).im} := by
    ext M
    exact Complex.nonneg_iff
  rw [hQ]
  exact (isClosed_le continuous_const (Complex.continuous_re.comp hv)).inter
    (isClosed_eq continuous_const (Complex.continuous_im.comp hv))

theorem balanced_PPT_event_measurable (d : ℕ) (hd : 0<d) :
    MeasurableSet {p : Chart d×FullU (Fin d) (Fin d) |
      (partialTranspose (spectralState (chartSpectrum d hd p.1) p.2)).PosSemidef} := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  apply posSemidefinite_isClosed.measurableSet.preimage
  apply Continuous.measurable
  apply continuous_partialTranspose.comp
  have hD : Continuous (fun p : Chart d×FullU (Fin d) (Fin d) =>
        Matrix.diagonal (fun i => (chartSpectrum d hd p.1 i:ℂ))) := by
    apply Continuous.matrix_diagonal
    apply continuous_pi
    exact fun i => Complex.continuous_ofReal.comp
      ((continuous_apply i).comp ((chartSpectrum_continuous d hd).comp continuous_fst))
  have hU : Continuous (fun p : Chart d×FullU (Fin d) (Fin d) => (p.2:DensityMatrix (Fin d) (Fin d))) :=
    continuous_subtype_val.comp continuous_snd
  exact (hU.matrix_mul hD).matrix_mul hU.matrix_conjTranspose

#print axioms sepDistance_eq_zero_iff
#print axioms balanced_PPT_event_measurable

end
end SeparableVolume
