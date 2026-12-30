import NT.QuantumInformation.LocalRanks.HaarOrbitTests
import NT.QuantumInformation.LocalRanks.BalancedExperiment
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

open Set Finset Matrix MeasureTheory Filter WithLp
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

lemma sum_via_embedding {I J G : Type*} [Fintype I] [Fintype J] [AddCommMonoid G]
    (e : I↪J) (f : J→G) (h : ∀ j, (¬ ∃ i,e i=j) → f j=0) :
    ∑ j,f j=∑ i,f (e i) := by
  classical
  calc
    _ = ∑ j∈(Finset.univ : Finset I).map e,f j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      exact h j (fun ⟨i,hi⟩ => hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩))
    _ = _ := Finset.sum_map _ _ _

/-- Compactness of a finite-dimensional convex hull, using the bounded
number of points in Carathéodory's theorem and zero-weight padding. -/
theorem compact_convexHull_of_finiteDimensional {E : Type*} [TopologicalSpace E]
    [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hc : IsCompact s) (hn : s.Nonempty) :
    IsCompact (convexHull ℝ s) := by
  classical
  let n := Module.finrank ℝ E+1
  let T : Set ((Fin n→ℝ)×(Fin n→E)) :=
    stdSimplex ℝ (Fin n) ×ˢ Set.pi Set.univ (fun _ => s)
  let f : ((Fin n→ℝ)×(Fin n→E))→E := fun w => ∑ i,w.1 i • w.2 i
  have hT : IsCompact T := (isCompact_stdSimplex ℝ (Fin n)).prod (isCompact_univ_pi fun _ => hc)
  have hf : Continuous f := by
    apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  suffices hh : f '' T=convexHull ℝ s by exact hh ▸ hT.image hf
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨w,z⟩,⟨hw,hz⟩,rfl⟩
    exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 (fun i => hz i (mem_univ _)) rfl
  · intro x hx
    obtain ⟨ι,fi,z,w,hz,hi,hw,hsum,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
    letI := fi
    have hd : Fintype.card ι≤Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hd
    obtain ⟨p,hp⟩ := hn
    let W := Function.extend e w (fun _ => 0)
    let Z := Function.extend e z (fun _ => p)
    have hWpos (i : Fin n) : 0≤W i := by
      by_cases h : ∃ j,e j=i
      · obtain ⟨j,rfl⟩ := h
        dsimp only [W]
        rw [e.injective.extend_apply]
        exact (hw j).le
      · dsimp only [W]
        rw [Function.extend_apply' _ _ _ h]
    have hWsum : ∑ i,W i=1 := by
      rw [sum_via_embedding e W (fun i hi => Function.extend_apply' _ _ _ hi)]
      simpa only [W,e.injective.extend_apply] using hsum
    have hZ (i : Fin n) : Z i∈s := by
      by_cases h : ∃ j,e j=i
      · obtain ⟨j,rfl⟩ := h
        dsimp only [Z]
        rw [e.injective.extend_apply]
        exact hz ⟨j,rfl⟩
      · dsimp only [Z]
        rw [Function.extend_apply' _ _ _ h]
        exact hp
    refine ⟨(W,Z),⟨⟨hWpos,hWsum⟩,fun i _ => hZ i⟩,?_⟩
    unfold f
    rw [sum_via_embedding e _ (fun i hi => by
      have hh : W i=0 := Function.extend_apply' _ _ _ hi
      simp only [hh,zero_smul])]
    simpa only [W,Z,e.injective.extend_apply] using he

variable {A D : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D] [Nonempty D]

theorem productPureDensities_compact :
    IsCompact (productPureDensities : Set (DensityMatrix A D)) := by
  let S := (Metric.sphere (0 : EuclideanSpace ℂ A) 1) ×ˢ
    (Metric.sphere (0 : EuclideanSpace ℂ D) 1)
  let f : (EuclideanSpace ℂ A)×(EuclideanSpace ℂ D) → DensityMatrix A D :=
    fun ab => Matrix.vecMulVec (tensorVector (WithLp.ofLp ab.1) (WithLp.ofLp ab.2))
      (star (tensorVector (WithLp.ofLp ab.1) (WithLp.ofLp ab.2)))
  have hS : IsCompact S := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    change Continuous (fun ab : (EuclideanSpace ℂ A)×(EuclideanSpace ℂ D) =>
      (ab.1 i.1 * ab.2 i.2) * star (ab.1 j.1 * ab.2 j.2))
    exact (((PiLp.continuous_apply 2 _ i.1).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 _ i.2).comp continuous_snd)).mul
      ((((PiLp.continuous_apply 2 _ j.1).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 _ j.2).comp continuous_snd)).star)
  have he : f '' S=(productPureDensities : Set (DensityMatrix A D)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
      have h₁ := EuclideanSpace.norm_sq_eq a
      have h₂ := EuclideanSpace.norm_sq_eq b
      rw [mem_sphere_zero_iff_norm.mp ha,one_pow] at h₁
      rw [mem_sphere_zero_iff_norm.mp hb,one_pow] at h₂
      exact ⟨WithLp.ofLp a,WithLp.ofLp b,h₁.symm,h₂.symm,rfl⟩
    · rintro M ⟨a,b,ha,hb,rfl⟩
      obtain ⟨a',ha'⟩ := sphere_of_squaredSize a ha
      obtain ⟨b',hb'⟩ := sphere_of_squaredSize b hb
      refine ⟨(a'.1,b'.1),⟨a'.2,b'.2⟩,?_⟩
      change vecMulVec (tensorVector (sphereCoordinates a') (sphereCoordinates b'))
        (star (tensorVector (sphereCoordinates a') (sphereCoordinates b')))=_
      rw [ha',hb']
  exact he ▸ hS.image hf

theorem separableDensities_compact :
    IsCompact (separableDensities : Set (DensityMatrix A D)) := by
  apply compact_convexHull_of_finiteDimensional productPureDensities_compact
  let a : A→ℂ := Pi.single (Classical.choice ‹Nonempty A›) (1:ℂ)
  let b : D→ℂ := Pi.single (Classical.choice ‹Nonempty D›) (1:ℂ)
  exact ⟨_,a,b,squaredSize_single _,squaredSize_single _,rfl⟩

theorem separableDensities_closed :
    IsClosed (separableDensities : Set (DensityMatrix A D)) :=
  separableDensities_compact.isClosed

theorem balanced_sep_event_measurable (d : ℕ) (hd : 0<d) :
    MeasurableSet {p : Chart d×FullU (Fin d) (Fin d) |
      spectralState (chartSpectrum d hd p.1) p.2 ∈ separableDensities} := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  apply separableDensities_closed.measurableSet.preimage
  apply Continuous.measurable
  have hD : Continuous (fun p : Chart d×FullU (Fin d) (Fin d) =>
        Matrix.diagonal (fun i => (chartSpectrum d hd p.1 i:ℂ))) := by
    apply Continuous.matrix_diagonal
    apply continuous_pi
    exact fun i => Complex.continuous_ofReal.comp
      ((continuous_apply i).comp ((chartSpectrum_continuous d hd).comp continuous_fst))
  have hU : Continuous (fun p : Chart d×FullU (Fin d) (Fin d) => (p.2:DensityMatrix (Fin d) (Fin d))) :=
    continuous_subtype_val.comp continuous_snd
  exact (hU.matrix_mul hD).matrix_mul hU.matrix_conjTranspose

#print axioms compact_convexHull_of_finiteDimensional
#print axioms balanced_sep_event_measurable
end
end SeparableVolume
