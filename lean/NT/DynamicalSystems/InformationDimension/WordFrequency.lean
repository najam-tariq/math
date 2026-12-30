import NT.DynamicalSystems.InformationDimension.PhaseBernoulli

open Set Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Topology BigOperators ENNReal ProbabilityTheory
open Function

namespace FOY
noncomputable section

/-- Indicator of the specified word at a specified start index. -/
def wordHit (w : List Bool) (j : ℕ) (x : Address) : ℝ :=
  (Strips.addressCylinder w).indicator (fun _ => 1) (tailAddress j x)

theorem tailAddress_measurable (j : ℕ) : Measurable (tailAddress j) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (j+i))

theorem wordHit_measurable (w : List Bool) (j : ℕ) : Measurable (wordHit w j) :=
  (measurable_const.indicator (Strips.addressCylinder_measurable w)).comp (tailAddress_measurable j)

theorem wordHit_bounds (w : List Bool) (j : ℕ) (x : Address) :
    0 ≤ wordHit w j x ∧ wordHit w j x ≤ 1 := by
  by_cases h : tailAddress j x ∈ Strips.addressCylinder w <;> simp [wordHit,h]

theorem Params.tailAddress_preserving (P : Params) (j : ℕ) :
    MeasurePreserving (tailAddress j) P.addressLaw P.addressLaw := by
  refine ⟨tailAddress_measurable j,?_⟩
  have hi := P.coord_independent.precomp (g := fun i => j+i)
    (show Injective (fun i : ℕ => j+i) from fun i k h => Nat.add_left_cancel h)
  have hm (i : ℕ) : Measurable (fun x : Address => x (j+i)) := measurable_pi_apply _
  have he := (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp hi
  change P.addressLaw.map (tailAddress j) = infinitePi (fun i : ℕ =>
    P.addressLaw.map (fun x : Address => x (j+i))) at he
  simpa only [Params.addressLaw,infinitePi_map_eval] using he

theorem Params.wordHit_mean (P : Params) (w : List Bool) (j : ℕ) :
    ∫ x, wordHit w j x ∂P.addressLaw = P.addressLaw.real (Strips.addressCylinder w) := by
  have hm : Measurable ((Strips.addressCylinder w).indicator (fun _ : Address => (1:ℝ))) :=
    measurable_const.indicator (Strips.addressCylinder_measurable w)
  have he := integral_map (tailAddress_measurable j).aemeasurable hm.aestronglyMeasurable
    (μ := P.addressLaw)
  rw [(P.tailAddress_preserving j).map_eq, integral_indicator (Strips.addressCylinder_measurable w),
    setIntegral_const,smul_eq_mul,mul_one] at he
  exact he.symm

theorem Params.wordHit_identDistrib (P : Params) (w : List Bool) (j k : ℕ) :
    IdentDistrib (wordHit w j) (wordHit w k) P.addressLaw P.addressLaw := by
  refine ⟨(wordHit_measurable w j).aemeasurable,(wordHit_measurable w k).aemeasurable,?_⟩
  let f := (Strips.addressCylinder w).indicator (fun _ : Address => (1:ℝ))
  have hm : Measurable f := measurable_const.indicator (Strips.addressCylinder_measurable w)
  change P.addressLaw.map (f ∘ tailAddress j) = P.addressLaw.map (f ∘ tailAddress k)
  rw [← Measure.map_map hm (tailAddress_measurable j),
    ← Measure.map_map hm (tailAddress_measurable k),
    (P.tailAddress_preserving j).map_eq,(P.tailAddress_preserving k).map_eq]

def wordIndices (w : List Bool) (j : ℕ) : Finset ℕ :=
  Finset.Ico j (j+w.length)

theorem wordHit_factors_on_block (w : List Bool) (j : ℕ) :
    ∃ f : (↥(wordIndices w j) → Bool) → ℝ, ∀ x : Address, wordHit w j x = f (fun i => x i) := by
  refine ⟨fun a => wordHit w j (fun i => if h : i ∈ wordIndices w j then a ⟨i,h⟩ else false),?_⟩
  intro x
  have he : prefixWord w.length (tailAddress j x) =
      prefixWord w.length (tailAddress j (fun i => if h : i ∈ wordIndices w j then x i else false)) := by
    apply prefixWord_congr
    intro i hi
    have hm : j+i ∈ wordIndices w j := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    simp [tailAddress,hm]
  simp only [wordHit,Set.indicator_apply,Strips.addressCylinder,Set.mem_setOf_eq,he]

theorem Params.wordHit_block_independent (P : Params) (w : List Bool) (j k : ℕ)
    (hd : Disjoint (wordIndices w j) (wordIndices w k)) :
    IndepFun (wordHit w j) (wordHit w k) P.addressLaw := by
  obtain ⟨f,hf⟩ := wordHit_factors_on_block w j
  obtain ⟨g,hg⟩ := wordHit_factors_on_block w k
  have hi := iIndepFun.indepFun_finset _ _ hd P.coord_independent (fun i => measurable_pi_apply i)
  have hc := hi.comp (φ := f) (ψ := g) Measurable.of_discrete Measurable.of_discrete
  rw [funext hf,funext hg]
  exact hc

theorem wordIndices_residue_disjoint (w : List Bool) (a : ℕ) {j k : ℕ} (h : j ≠ k) :
    Disjoint (wordIndices w (j*w.length+a)) (wordIndices w (k*w.length+a)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hi' := Finset.mem_Ico.mp hi
  have hj' := Finset.mem_Ico.mp hj
  rcases lt_or_gt_of_ne h with h'|h'
  · have hp := Nat.mul_le_mul_right w.length (Nat.succ_le_of_lt h')
    simp only [Nat.succ_mul] at hp
    omega
  · have hp := Nat.mul_le_mul_right w.length (Nat.succ_le_of_lt h')
    simp only [Nat.succ_mul] at hp
    omega

/-- The strong law along one residue class of starts. No independence
is assumed for overlapping words. -/
theorem Params.word_frequency_residue (P : Params) (w : List Bool) (a : ℕ) :
    ∀ᵐ x ∂P.addressLaw, Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range n, wordHit w (j*w.length+a) x)/(n:ℝ)) atTop
      (𝓝 (P.addressLaw.real (Strips.addressCylinder w))) := by
  let X (j : ℕ) := wordHit w (j*w.length+a)
  have hXi : Integrable (X 0) P.addressLaw := by
    exact (integrable_const (1:ℝ)).mono' (wordHit_measurable w _).aestronglyMeasurable
      (Eventually.of_forall (fun x => by
        have h := wordHit_bounds w (0*w.length+a) x
        change ‖wordHit w (0*w.length+a) x‖ ≤ 1
        simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2))
  have hind : Pairwise ((· ⟂ᵢ[P.addressLaw] ·) on X) :=
    fun j k h => P.wordHit_block_independent w _ _ (wordIndices_residue_disjoint w a h)
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P.addressLaw P.addressLaw :=
    P.wordHit_identDistrib w _ _
  have hL := strong_law_ae_real X hXi hind hident
  change ∀ᵐ x ∂P.addressLaw, Tendsto (fun n : ℕ =>
    (∑ j ∈ Finset.range n, wordHit w (j*w.length+a) x)/(n:ℝ)) atTop
    (𝓝 (∫ x, wordHit w (0*w.length+a) x ∂P.addressLaw)) at hL
  rwa [P.wordHit_mean] at hL

#print axioms Params.word_frequency_residue

end
end FOY
