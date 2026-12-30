import NT.MathematicalPhysics.Aklt.AveragedLocalEnergy

open Complex Finset Matrix Set Filter
open scoped BigOperators Matrix ComplexOrder ComplexConjugate Topology

namespace AKLT.FiniteTensor

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Normalized positive density matrices in the ordinary entrywise
topology on a fixed finite matrix algebra. -/
def densitySet (I : Type*) [Fintype I] : Set (Matrix I I ℂ) :=
  {D | D.PosSemidef ∧ D.trace=1}

theorem density_entry_norm_le_one (D : Matrix I I ℂ) (hD : D.PosSemidef)
    (htr : D.trace=1) (i j : I) : ‖D i j‖≤1 := by
  classical
  have hmode (k a : I) : ‖densityMode hD k a‖≤1 := by
    have hh : Complex.normSq (densityMode hD k a)≤1 := by
      rw [←densityMode_norm hD k]
      exact single_le_sum (fun i _ => Complex.normSq_nonneg _) (mem_univ a)
    rw [Complex.normSq_eq_norm_sq] at hh
    nlinarith [norm_nonneg (densityMode hD k a)]
  rw [density_eigen_entry hD i j]
  calc
    _ ≤ ∑ k, ‖(densityWeight hD k:ℂ) * densityMode hD k i * conj (densityMode hD k j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k, densityWeight hD k := by
      apply sum_le_sum
      intro k _
      rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_of_nonneg (densityWeight_nonneg hD k)]
      calc
        _ ≤ densityWeight hD k * ‖densityMode hD k i‖ :=
          mul_le_of_le_one_right (mul_nonneg (densityWeight_nonneg hD k) (norm_nonneg _)) (hmode k j)
        _ ≤ _ := mul_le_of_le_one_right (densityWeight_nonneg hD k) (hmode k i)
    _ = _ := densityWeight_sum hD htr

omit [Fintype I] [DecidableEq I] in
theorem continuous_matrix_entry (i j : I) : Continuous (fun D : Matrix I I ℂ => D i j) :=
  (continuous_apply j).comp (continuous_apply i)

omit [DecidableEq I] in
theorem continuous_matrix_trace : Continuous (fun D : Matrix I I ℂ => D.trace) := by
  unfold Matrix.trace Matrix.diag
  exact continuous_finset_sum _ (fun i _ => continuous_matrix_entry i i)

omit [DecidableEq I] in
theorem continuous_matrix_trace_mul_left (A : Matrix I I ℂ) :
    Continuous (fun D : Matrix I I ℂ => (A*D).trace) := by
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ (fun i _ => continuous_finset_sum _ (fun j _ =>
    continuous_const.mul (continuous_matrix_entry j i)))

omit [DecidableEq I] in
private theorem continuous_quadratic (x : I → ℂ) :
    Continuous (fun D : Matrix I I ℂ => star x ⬝ᵥ (D *ᵥ x)) := by
  simp only [Matrix.mulVec,dotProduct]
  exact continuous_finset_sum _ (fun i _ => continuous_const.mul
    (continuous_finset_sum _ (fun j _ => (continuous_matrix_entry i j).mul continuous_const)))

omit [Fintype I] [DecidableEq I] in
private theorem isClosed_hermitian : IsClosed {D : Matrix I I ℂ | D.IsHermitian} := by
  have he : {D : Matrix I I ℂ | D.IsHermitian} =
      ⋂ i : I, ⋂ j : I, {D : Matrix I I ℂ | conj (D j i)=D i j} := by
    ext D
    simp only [mem_setOf_eq,mem_iInter]
    exact ⟨fun h i j => congrFun (congrFun h.eq i) j,fun h => Matrix.ext h⟩
  rw [he]
  exact isClosed_iInter (fun i => isClosed_iInter (fun j =>
    isClosed_eq (Complex.continuous_conj.comp (continuous_matrix_entry j i)) (continuous_matrix_entry i j)))

omit [DecidableEq I] in
private theorem isClosed_nonneg_quad (x : I → ℂ) :
    IsClosed {D : Matrix I I ℂ | 0 ≤ star x ⬝ᵥ (D *ᵥ x)} := by
  have he : {D : Matrix I I ℂ | 0 ≤ star x ⬝ᵥ (D *ᵥ x)} =
      {D : Matrix I I ℂ | 0≤(star x ⬝ᵥ (D *ᵥ x)).re} ∩
      {D : Matrix I I ℂ | 0=(star x ⬝ᵥ (D *ᵥ x)).im} := by
    ext D
    exact Complex.nonneg_iff
  rw [he]
  exact (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_quadratic x))).inter
    (isClosed_eq continuous_const (Complex.continuous_im.comp (continuous_quadratic x)))

theorem isClosed_densitySet : IsClosed (densitySet I) := by
  have he : densitySet I = ({D : Matrix I I ℂ | D.IsHermitian} ∩
      (⋂ x : I → ℂ, {D : Matrix I I ℂ | 0 ≤ star x ⬝ᵥ (D *ᵥ x)})) ∩
      {D | D.trace=1} := by
    ext D
    simp only [densitySet,mem_setOf_eq,mem_inter_iff,mem_iInter,Matrix.posSemidef_iff_dotProduct_mulVec]
  rw [he]
  exact (isClosed_hermitian.inter (isClosed_iInter isClosed_nonneg_quad)).inter
    (isClosed_eq continuous_matrix_trace continuous_const)

theorem isCompact_densitySet : IsCompact (densitySet I) := by
  refine (isCompact_closedBall (0:ℂ) 1).matrix.of_isClosed_subset (isClosed_densitySet (I:=I)) ?_
  intro D hD i j
  simpa [Metric.mem_closedBall,dist_zero_right] using density_entry_norm_le_one D hD.1 hD.2 i j

/-- If all zero-energy densities obey an observable bound, densities
with energy converging to zero obey it eventually up to any tolerance.
The same compact state space is used for the whole sequence. -/
theorem eventually_le_of_tendsto_density_energy
    (D : ℕ → Matrix I I ℂ) (hD : ∀ n, D n∈densitySet I)
    (E F : Matrix I I ℂ → ℝ) (hE : Continuous E) (hF : Continuous F)
    (hlim : Tendsto (fun n => E (D n)) atTop (𝓝 0)) (B ε : ℝ) (hε : 0<ε)
    (hb : ∀ M∈densitySet I, E M=0 → F M≤B) :
    ∀ᶠ n in atTop, F (D n)≤B+ε := by
  by_contra h
  have hh : ∃ᶠ n in atTop, D n ∈ densitySet I ∩ {M | B+ε≤F M} :=
    (not_eventually.mp h).mono (fun n hn => ⟨hD n,(le_of_lt (lt_of_not_ge hn))⟩)
  have hc : IsCompact (densitySet I ∩ {M | B+ε≤F M}) :=
    (isCompact_densitySet (I:=I)).inter_right (isClosed_le continuous_const hF)
  letI : FirstCountableTopology (Matrix I I ℂ) :=
    inferInstanceAs (FirstCountableTopology (I → I → ℂ))
  obtain ⟨M,hm,k,hk,hkL⟩ := hc.tendsto_subseq' hh
  have h0 : E M=0 := tendsto_nhds_unique ((hE.continuousAt (x:=M)).tendsto.comp hkL)
    (hlim.comp hk.tendsto_atTop)
  have hbound := hb M hm.1 h0
  have hbad : B+ε≤F M := hm.2
  linarith

#print axioms density_entry_norm_le_one
#print axioms isCompact_densitySet
#print axioms eventually_le_of_tendsto_density_energy

end AKLT.FiniteTensor

namespace AKLT.CoarseRegion

open FiniteTensor LocalAlgebra

attribute [local instance] siteDecEq

/-- On every fixed host cube, a bound valid for all actual zero-energy
local states passes to the translation averages of an arbitrary
algebraic ground state, with an arbitrarily small tolerance.
This uses finite density compactness, not a global state-space limit. -/
theorem averagedCube_eventually_eval_le (d M : ℕ)
    (ω : AKLTAlgebraicState d) (hG : IsAlgebraicGroundState d ω)
    (A : PhysicalLocal d (CubeSites d M)) (B ε : ℝ) (hε : 0<ε)
    (hB : ∀ σ : MatrixState (Config (Fin (2*(d+1)+1)) (CubeSites d M)),
      (σ.eval (physicalCubeHamiltonian d M)).re=0 → (σ.eval A).re≤B) :
    ∀ᶠ n : ℕ in atTop,
      ((cubeTranslationAverage d (n+1) (Nat.succ_pos n) ω).evalLocal (CubeSites d M) A).re ≤ B+ε := by
  let S := CubeSites d M
  let η (n : ℕ) := cubeTranslationAverage d (n+1) (Nat.succ_pos n) ω
  let ρ (n : ℕ) := (η n).localDensity S
  let H := physicalCubeHamiltonian d M
  let E (D : PhysicalLocal d S) := (H*D).trace.re
  let F (D : PhysicalLocal d S) := (A*D).trace.re
  have hρ (n : ℕ) : ρ n ∈ densitySet (Config (Fin (2*(d+1)+1)) S) :=
    ⟨(η n).localDensity_positive S,(η n).localDensity_trace_one S⟩
  have he (n) : E (ρ n)=cubeEnergy d M (η n) :=
    (congrArg Complex.re (((η n).localState S).trace_density H)).symm
  have hf (n) : F (ρ n)=((η n).evalLocal S A).re :=
    (congrArg Complex.re (((η n).localState S).trace_density A)).symm
  have hlim : Tendsto (fun n => E (ρ n)) atTop (𝓝 0) := by
    simp_rw [he]
    exact cubeTranslationAverage_local_energy_zero d M ω hG
  have hb (D : PhysicalLocal d S) (hD : D∈densitySet (Config (Fin (2*(d+1)+1)) S))
      (hzero : E D=0) : F D≤B :=
    hB (MatrixState.ofDensity D hD.1 hD.2) hzero
  have htt := eventually_le_of_tendsto_density_energy ρ hρ E F
    (Complex.continuous_re.comp (continuous_matrix_trace_mul_left H))
    (Complex.continuous_re.comp (continuous_matrix_trace_mul_left A))
    hlim B ε hε hb
  exact htt.mono (fun n h => (hf n) ▸ h)

#print axioms averagedCube_eventually_eval_le

end AKLT.CoarseRegion
