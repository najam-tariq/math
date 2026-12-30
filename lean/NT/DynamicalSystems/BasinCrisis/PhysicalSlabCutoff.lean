import NT.DynamicalSystems.BasinCrisis.PhysicalSheetReferenceJets
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace BasinCrisis

open Set Filter Metric Function
open scoped Topology
noncomputable section

/-- Vanishing on a neighborhood forces every iterated derivative to
vanish. This also covers order zero. -/
private theorem iteratedFDeriv_zero_off_tsupport
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E→F} {p : E} (hp : p ∉ tsupport f) (j : ℕ) :
    iteratedFDeriv ℝ j f p=0 := by
  have he : f =ᶠ[𝓝 p] (0:E→F) := notMem_tsupport_iff_eventuallyEq.mp hp
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply]

/-- Multiply a locally smooth perturbation by a global cutoff.
Its global derivative cost is controlled by the local derivative
bound on the cutoff support alone. -/
theorem cutoff_smul_iteratedFDeriv_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {χ : E→ℝ} {f : E→F} {m : ℕ} {A ρ : ℝ}
    (hχ : ContDiff ℝ m χ) (hχU : tsupport χ ⊆ U) (hf : ContDiffOn ℝ m f U)
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ)
    (hCut : ∀ p (j : ℕ), j ≤ m → ‖iteratedFDeriv ℝ j χ p‖ ≤ A)
    (hJet : ∀ p ∈ U, ∀ j : ℕ, j ≤ m → ‖iteratedFDeriv ℝ j f p‖ ≤ ρ) :
    ContDiff ℝ m (fun p => χ p • f p) ∧ ∀ p (n : ℕ), n ≤ m →
      ‖iteratedFDeriv ℝ n (fun p => χ p • f p) p‖ ≤ A*ρ*2^n := by
  have hχf : ContDiffOn ℝ m (fun p => χ p • f p) U := hχ.contDiffOn.smul hf
  have hzero {p : E} (hp : p ∉ tsupport χ) :
      (fun p => χ p • f p) =ᶠ[𝓝 p] (0:E→F) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with z hz
    have hz' : χ z=0 := hz
    rw [hz',zero_smul]
    rfl
  refine ⟨contDiff_iff_contDiffAt.mpr (fun p => ?_),fun p n hn => ?_⟩
  · by_cases hp : p∈U
    · exact hχf.contDiffAt (hU.mem_nhds hp)
    · exact contDiff_const.contDiffAt.congr_of_eventuallyEq (hzero (fun h => hp (hχU h)))
  · by_cases hp : p∈U
    · have hn' : (n : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hn
      have he := norm_iteratedFDerivWithin_smul_le hχ.contDiffOn hf hU.uniqueDiffOn hp hn'
      simp only [iteratedFDerivWithin_of_isOpen _ hU hp] at he
      refine he.trans ?_
      calc
        _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*(A*ρ) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          have hc := hCut p j (by omega)
          have hf' := hJet p hp (n-j) (by omega)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hc hf' (norm_nonneg _) hA) (by positivity)
        _ = A*ρ*2^n := by
          rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    · have hz := ((hzero (fun h => hp (hχU h))).iteratedFDeriv ℝ n).eq_of_nhds
      rw [iteratedFDeriv_zero,Pi.zero_apply] at hz
      rw [hz,norm_zero]
      positivity

/-- Compact support supplies a uniform bound on all the derivatives
up to the fixed finite order used by the graph construction. -/
theorem compact_support_iteratedFDeriv_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E→F} {m : ℕ} (hf : ContDiff ℝ m f) (hk : HasCompactSupport f) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ p (n : ℕ), n ≤ m → ‖iteratedFDeriv ℝ n f p‖ ≤ A := by
  have hc (n : ℕ) (hn : n ≤ m) : ∃ A : ℝ, ∀ p ∈ tsupport f, ‖iteratedFDeriv ℝ n f p‖ ≤ A :=
    hk.exists_bound_of_continuousOn (hf.continuous_iteratedFDeriv (by exact_mod_cast hn)).continuousOn
  classical
  let B (n : ℕ) := if hn : n ≤ m then (hc n hn).choose else 0
  let A := ∑ n ∈ Finset.range (m+1), max 1 (B n)
  have hmax (n : ℕ) (hn : n ≤ m) : max 1 (B n) ≤ A := by
    unfold A
    exact Finset.single_le_sum (fun _ _ => (zero_le_one : (0:ℝ)≤1).trans (le_max_left _ _))
      (Finset.mem_range.mpr (by omega))
  have hA : 1 ≤ A := (le_max_left _ _).trans (hmax 0 (Nat.zero_le _))
  refine ⟨A,hA,fun p n hn => ?_⟩
  by_cases hp : p∈tsupport f
  · have hBn : ‖iteratedFDeriv ℝ n f p‖ ≤ B n := by
      simpa only [B,dif_pos hn] using (hc n hn).choose_spec p hp
    exact hBn.trans ((le_max_right _ _).trans (hmax n hn))
  · rw [iteratedFDeriv_zero_off_tsupport hp,norm_zero]
    linarith

/-- Height and the two passive parameters, without either lifted
circle coordinate. -/
abbrev PhysicalSheetSlabCoordinates := ℝ × (ℝ × ℝ)

def physicalSheetSlabProjection : PhysicalSheetInput →L[ℝ] PhysicalSheetSlabCoordinates :=
  let Z := ContinuousLinearMap.fst ℝ PhysicalSheetCenter ℝ
  let Q := ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ)
  let H := ContinuousLinearMap.snd ℝ ℝ ℝ
  let M := ContinuousLinearMap.snd ℝ (ℝ×ℝ) (ℝ×ℝ)
  (H.comp (Q.comp Z)).prod (M.comp Z)

theorem physicalSheetSlabProjection_norm : ‖physicalSheetSlabProjection‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change max ‖p.1.1.2‖ ‖p.1.2‖ ≤ 1*max (max ‖p.1.1‖ ‖p.1.2‖) ‖p.2‖
  rw [one_mul]
  exact (max_le ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)).trans (le_max_left _ _)

def physicalSheetSlabCutoff {c : PhysicalSheetSlabCoordinates} (b : ContDiffBump c) :
    PhysicalSheetInput→ℝ :=
  b ∘ physicalSheetSlabProjection

theorem physicalSheetSlabCutoff_contDiff {c : PhysicalSheetSlabCoordinates} (b : ContDiffBump c)
    (n : ℕ∞) :
    ContDiff ℝ n (physicalSheetSlabCutoff b) :=
  b.contDiff.comp physicalSheetSlabProjection.contDiff

theorem physicalSheetSlabCutoff_tsupport {c : PhysicalSheetSlabCoordinates} (b : ContDiffBump c) :
    tsupport (physicalSheetSlabCutoff b) ⊆ physicalSheetSlabProjection ⁻¹' closedBall c b.rOut := by
  apply closure_minimal _ (isClosed_closedBall.preimage physicalSheetSlabProjection.continuous)
  intro p hp
  change physicalSheetSlabProjection p ∈ closedBall c b.rOut
  apply ball_subset_closedBall
  rw [← b.support_eq]
  exact hp

theorem physicalSheetSlabCutoff_bounds {c : PhysicalSheetSlabCoordinates} (b : ContDiffBump c)
    (m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ p (n : ℕ), n ≤ m →
      ‖iteratedFDeriv ℝ n (physicalSheetSlabCutoff b) p‖ ≤ A := by
  obtain ⟨A,hA,hB⟩ := compact_support_iteratedFDeriv_bound
    (show ContDiff ℝ m (b : PhysicalSheetSlabCoordinates→ℝ) from b.contDiff) b.hasCompactSupport
  let Q := physicalSheetSlabProjection
  refine ⟨A,hA,fun p n hn => ?_⟩
  change ‖iteratedFDeriv ℝ n (b ∘ Q) p‖ ≤ A
  rw [Q.iteratedFDeriv_comp_right b.contDiff p (show (n:WithTop ℕ∞) ≤ (m:WithTop ℕ∞) by exact_mod_cast hn)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hpow : ‖Q‖^n ≤ 1 := pow_le_one₀ (norm_nonneg _) physicalSheetSlabProjection_norm
  exact (mul_le_of_le_one_right (norm_nonneg _) hpow).trans (hB (Q p) n hn)

/-- Moving the center of a fixed-radius window does not change the
cutoff budget. In particular a family of angular seed parameters
can reuse the same constant. -/
theorem physicalSheetSlabCutoff_bounds_uniform (b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates))
    (m : ℕ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (c : PhysicalSheetSlabCoordinates) (b : ContDiffBump c),
      b.rIn=b0.rIn → b.rOut=b0.rOut → ∀ p (j : ℕ), j ≤ m →
      ‖iteratedFDeriv ℝ j (physicalSheetSlabCutoff b) p‖ ≤ A := by
  obtain ⟨A,hA,h0⟩ := physicalSheetSlabCutoff_bounds b0 m
  refine ⟨A,hA,fun c b hi ho p j hj => ?_⟩
  let a : PhysicalSheetInput := (((0,c.1),c.2),0)
  have he : physicalSheetSlabCutoff b = fun q => physicalSheetSlabCutoff b0 (q-a) := by
    funext q
    change b (physicalSheetSlabProjection q)=b0 (physicalSheetSlabProjection (q-a))
    rw [map_sub,show physicalSheetSlabProjection a=c by rfl,b.apply,b0.apply,hi,ho,sub_zero]
  rw [he,iteratedFDeriv_comp_sub]
  exact h0 (p-a) j hj

#print axioms cutoff_smul_iteratedFDeriv_bound
#print axioms physicalSheetSlabCutoff_tsupport
#print axioms physicalSheetSlabCutoff_bounds
#print axioms physicalSheetSlabCutoff_bounds_uniform

end
end BasinCrisis
