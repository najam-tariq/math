import NT.DiscreteGeometry.MixedPackings.SuspensionAmbient
import Mathlib.MeasureTheory.Measure.MeasuredSets

open Set Finset Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory MeasurableSpace
open scoped ENNReal Pointwise symmDiff

namespace TSStack
noncomputable section

/-- Membership is decided by the marks at these finitely many indices. -/
def DependsOn (S : Finset ℤ) (A : Set Marks) : Prop :=
  ∀ x y : Marks, (∀ i∈S, x i=y i) → (x∈A ↔ y∈A)

def cylinderRing : Set (Set Marks) := { A | ∃ S, DependsOn S A }

theorem dependsOn_factor {S : Finset ℤ} {A : Set Marks} (hA : DependsOn S A) :
    ∃ B : Set (↥S→Bool), A = (fun x : Marks => fun i : S => x i) ⁻¹' B := by
  classical
  let lift (x : ↥S→Bool) (i : ℤ) := if h : i∈S then x ⟨i,h⟩ else false
  refine ⟨{x | lift x∈A},?_⟩
  ext x
  exact hA x (lift (fun i => x i)) (fun i hi => by simp [lift,hi])

theorem dependsOn_measurable {S : Finset ℤ} {A : Set Marks} (hA : DependsOn S A) :
    MeasurableSet A := by
  obtain ⟨B,rfl⟩ := dependsOn_factor hA
  have h : Measurable (fun x : Marks => fun i : ↥S => x i.val) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val)
  exact h MeasurableSet.of_discrete

theorem cylinderRing_ring : IsSetRing cylinderRing where
  empty_mem := ⟨∅,fun _ _ _ => Iff.rfl⟩
  union_mem := by
    classical
    rintro A B ⟨S,hS⟩ ⟨T,hT⟩
    refine ⟨S∪T,fun x y h => ?_⟩
    exact or_congr (hS x y fun i hi => h i (Finset.mem_union_left _ hi))
      (hT x y fun i hi => h i (Finset.mem_union_right _ hi))
  diff_mem := by
    classical
    rintro A B ⟨S,hS⟩ ⟨T,hT⟩
    refine ⟨S∪T,fun x y h => ?_⟩
    exact and_congr (hS x y fun i hi => h i (Finset.mem_union_left _ hi))
      (not_congr (hT x y fun i hi => h i (Finset.mem_union_right _ hi)))

theorem cylinderRing_generates : (inferInstance : MeasurableSpace Marks) = generateFrom cylinderRing := by
  apply le_antisymm
  · rw [show (inferInstance : MeasurableSpace Marks) = MeasurableSpace.pi from rfl,
      MeasurableSpace.pi_eq_generateFrom_projections]
    apply generateFrom_mono
    rintro _ ⟨i,A,_,rfl⟩
    refine ⟨{i},fun x y he => ?_⟩
    change x i∈A ↔ y i∈A
    rw [he i (Finset.mem_singleton_self i)]
  · apply generateFrom_le
    exact fun _ ⟨_,h⟩ => dependsOn_measurable h

theorem cylinderRing_approx {A : Set Marks} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0<ε) :
    ∃ B ∈ cylinderRing, fairLaw ℤ (B ∆ A)<ε := by
  apply exists_measure_symmDiff_lt_of_generateFrom_isSetRing cylinderRing_ring _ cylinderRing_generates hA hε
  refine ⟨{univ},Set.countable_singleton _,?_ ,by simp⟩
  intro s hs
  rw [mem_singleton_iff.mp hs]
  exact ⟨∅,fun _ _ _ => Iff.rfl⟩

theorem dependsOn_inter_measure {A B : Set Marks} {S T : Finset ℤ}
    (hA : DependsOn S A) (hB : DependsOn T B) (hST : Disjoint S T) :
    fairLaw ℤ (A∩B)=fairLaw ℤ A*fairLaw ℤ B := by
  obtain ⟨A',rfl⟩ := dependsOn_factor hA
  obtain ⟨B',rfl⟩ := dependsOn_factor hB
  have hi : iIndepFun (fun (i : ℤ) (ω : Marks) => ω i) (fairLaw ℤ) :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have h := iIndepFun.indepFun_finset S T hST hi (fun i => measurable_pi_apply i)
  exact h.meas_inter ⟨A',MeasurableSet.of_discrete,rfl⟩ ⟨B',MeasurableSet.of_discrete,rfl⟩

theorem exists_translate_disjoint (S : Finset ℤ) :
    ∃ k : ℤ, Disjoint S (S.image (fun i => k+i)) := by
  obtain ⟨l,hl⟩ := S.finite_toSet.bddBelow
  obtain ⟨u,hu⟩ := S.finite_toSet.bddAbove
  refine ⟨u-l+1,Finset.disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨y,hy',hxy⟩ := Finset.mem_image.mp hy
  have lh : l≤y := hl hy'
  have uh : x≤u := hu hx
  omega

theorem dependsOn_shift {A : Set Marks} {S : Finset ℤ} (h : DependsOn S A) (k : ℤ) :
    DependsOn (S.image (fun i => k+i)) (markShift k ⁻¹' A) :=
  fun x y he => h _ _ (fun i hi => he _ (Finset.mem_image_of_mem _ hi))

theorem inter_symmDiff_subset (A B C D : Set Marks) :
    (A∩B) ∆ (C∩D) ⊆ (A ∆ C) ∪ (B ∆ D) := by
  intro x
  simp only [Set.mem_symmDiff,Set.mem_inter_iff,Set.mem_union]
  tauto

/-- Zero-one law for measurable events invariant under integer shifts
of a bi-infinite iid fair word. Finite-cylinder approximation reduces
the proof to independence of disjoint blocks. -/
theorem invariant_mark_zero_one {E : Set Marks} (hE : MeasurableSet E)
    (hInv : ∀ k : ℤ, markShift k ⁻¹' E=E) :
    fairLaw ℤ E=0 ∨ fairLaw ℤ E=1 := by
  let μ := fairLaw ℤ
  let e := μ.real E
  have he : ∀ ε : ℝ, 0<ε → |e-e^2| ≤ 4*ε := by
    intro ε hε
    obtain ⟨A,⟨S,hS⟩,hAε⟩ := cylinderRing_approx hE (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨k,hk⟩ := exists_translate_disjoint S
    let B := markShift k ⁻¹' A
    let a := μ.real A
    have hAk : MeasurableSet A := dependsOn_measurable hS
    have hBk : MeasurableSet B := (markShift_preserving k).measurable hAk
    have hB := (markShift_preserving k).measure_preimage hAk.nullMeasurableSet
    change μ B = μ A at hB
    have hi := dependsOn_inter_measure hS (dependsOn_shift hS k) hk
    change μ (A∩B)=μ A*μ B at hi
    rw [hB] at hi
    have hI : μ.real (A∩B)=a^2 := by
      simp [a,measureReal_def,hi,ENNReal.toReal_mul,pow_two]
    have hD₁ : μ.real (A ∆ E)<ε := by
      have ht := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hAε
      simpa only [measureReal_def,ENNReal.toReal_ofReal hε.le] using ht
    have hD₂ : μ.real (B ∆ E)<ε := by
      have ht := (markShift_preserving k).measure_preimage
        (hAk.symmDiff hE).nullMeasurableSet
      rw [preimage_symmDiff,hInv k] at ht
      change μ (B ∆ E)=μ (A ∆ E) at ht
      simpa only [measureReal_def,ht] using hD₁
    have hDiff : |a-e|≤ε :=
      (abs_measureReal_sub_le_measureReal_symmDiff hAk.nullMeasurableSet hE.nullMeasurableSet).trans hD₁.le
    have hDiff₂ : |a^2-e|≤2*ε := by
      have hm := abs_measureReal_sub_le_measureReal_symmDiff
        (hAk.inter hBk).nullMeasurableSet (hE.inter hE).nullMeasurableSet (μ := μ)
      rw [hI,inter_self] at hm
      apply hm.trans
      have hu : μ.real ((A∩B) ∆ (E∩E)) ≤ μ.real ((A ∆ E)∪(B ∆ E)) :=
        measureReal_mono (inter_symmDiff_subset A B E E)
      rw [inter_self] at hu
      exact hu.trans ((measureReal_union_le _ _).trans (by linarith only [hD₁,hD₂]))
    have ha₀ : 0≤a := measureReal_nonneg
    have he₀ : 0≤e := measureReal_nonneg
    have ha₁ : a≤1 := measureReal_le_one
    have he₁ : e≤1 := measureReal_le_one
    have hSquares : |a^2-e^2| ≤ 2*ε := by
      rw [show a^2-e^2=(a-e)*(a+e) by ring,abs_mul,abs_of_nonneg (add_nonneg ha₀ he₀)]
      have hh := mul_le_mul hDiff (show a+e≤2 by linarith only [ha₁,he₁])
        (add_nonneg ha₀ he₀) hε.le
      linarith only [hh]
    have ht := abs_add_le (e-a^2) (a^2-e^2)
    have hs : |e-a^2|≤2*ε := by rwa [abs_sub_comm]
    calc
      |e-e^2| = |(e-a^2)+(a^2-e^2)| := by congr 1; ring
      _ ≤ _ := ht
      _ ≤ _ := by linarith only [hs,hSquares]
  have hz : e-e^2=0 := by
    by_contra hh
    have hpos := abs_pos.mpr hh
    have hh' := he (|e-e^2|/5) (by positivity)
    linarith only [hh',hpos]
  have hx : e*(1-e)=0 := by nlinarith only [hz]
  rcases mul_eq_zero.mp hx with h|h
  · left
    have he' : (μ E).toReal=0 := h
    exact ((ENNReal.toReal_eq_zero_iff _).mp he').resolve_right (measure_ne_top _ _)
  · right
    have he' : (μ E).toReal=1 := by change e=1; linarith only [h]
    have hF : μ E≠∞ := measure_ne_top _ _
    simpa [he'] using (ENNReal.ofReal_toReal hF).symm

#print axioms invariant_mark_zero_one

end
end TSStack
