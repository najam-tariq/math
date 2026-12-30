import Mathlib

namespace KruskalLength

open MvPolynomial Finset Set
open scoped BigOperators

abbrev Poly (ι : Type*) := MvPolynomial ι ℝ

/-- Polynomials accessible after the listed multiplication registers:
arbitrary linear operations on those registers, inputs, and constants. -/
noncomputable def workspace {ι : Type*} (registers : List (Poly ι)) : Submodule ℝ (Poly ι) :=
  Submodule.span ℝ (({1} ∪ range (X : ι → Poly ι)) ∪ {p | p ∈ registers})

theorem input_mem {ι : Type*} (registers : List (Poly ι)) (i : ι) :
    X i ∈ workspace registers :=
  Submodule.subset_span (Or.inl (Or.inr ⟨i,rfl⟩))

theorem register_mem {ι : Type*} {registers : List (Poly ι)} {p : Poly ι}
    (h : p ∈ registers) : p ∈ workspace registers :=
  Submodule.subset_span (Or.inr h)

theorem workspace_mono {ι : Type*} {r s : List (Poly ι)} (h : r ⊆ s) :
    workspace r ≤ workspace s := by
  apply Submodule.span_mono
  intro p hp
  rcases hp with hp | hp
  · exact Or.inl hp
  · exact Or.inr (h hp)

/-- A division-free straight-line program grouped by active multiplications.
Newest registers come first. The two factors of a paid multiplication have
to depend on the inputs, and may use any previous register. -/
inductive ActiveRun (ι : Type*) : List (Poly ι) → Prop
  | none : ActiveRun ι []
  | mul {s : List (Poly ι)} {u v : Poly ι} :
      ActiveRun ι s → u ∈ workspace s → v ∈ workspace s →
        (∀ a : ℝ, u ≠ C a) → (∀ a : ℝ, v ≠ C a) → ActiveRun ι (u*v :: s)

def CanCompute {ι Ω : Type*} (f : Ω → Poly ι) (n : ℕ) : Prop :=
  ∃ s : List (Poly ι), ActiveRun ι s ∧ s.length=n ∧ ∀ i, f i ∈ workspace s

noncomputable def lengthScore {ι Ω : Type*} (f : Ω → Poly ι) : ℕ :=
  sInf {n | CanCompute f n}

theorem lengthScore_upper {ι Ω : Type*} {f : Ω → Poly ι} {n : ℕ}
    (h : CanCompute f n) : lengthScore f ≤ n :=
  Nat.sInf_le h

theorem lengthScore_achieved {ι Ω : Type*} {f : Ω → Poly ι}
    (h : ∃ n, CanCompute f n) : CanCompute f (lengthScore f) :=
  Nat.sInf_mem h

theorem lengthScore_zero {ι Ω : Type*} :
    lengthScore (0 : Ω → Poly ι)=0 :=
  Nat.eq_zero_of_le_zero (lengthScore_upper ⟨[],ActiveRun.none, rfl,fun _ => (workspace []).zero_mem⟩)

private theorem variable_not_constant {ι : Type*} (i : ι) (a : ℝ) :
    (X i : Poly ι) ≠ C a := by
  intro h
  have he := congrArg totalDegree h
  simp at he

/-- Any finite list of bilinear input-coordinate products is an actual
program in the active multiplication model. -/
theorem coordinateProducts_run {ι κ : Type*} (pairs : List (ι × κ)) :
    ActiveRun (ι ⊕ κ) (pairs.map (fun ij => X (.inl ij.1)*X (.inr ij.2))) := by
  induction pairs with
  | nil => exact ActiveRun.none
  | cons a s hs =>
    exact ActiveRun.mul hs (input_mem _ _) (input_mem _ _)
      (variable_not_constant _) (variable_not_constant _)

/-- The source's array is identified with its polynomial bilinear outputs. -/
noncomputable def arrayOutput {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → Ω → ℝ) (k : Ω) : Poly (ι ⊕ κ) :=
  ∑ i, ∑ j, A i j k • (X (.inl i)*X (.inr j))

theorem arrayOutput_computable {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → Ω → ℝ) : ∃ n, CanCompute (arrayOutput A) n := by
  classical
  let p : List (ι × κ) := (Finset.univ : Finset (ι × κ)).toList
  let s := p.map fun ij => (X (.inl ij.1)*X (.inr ij.2) : Poly (ι ⊕ κ))
  refine ⟨s.length,s,coordinateProducts_run p,rfl,?_⟩
  intro k
  apply (workspace s).sum_mem
  intro i _
  apply (workspace s).sum_mem
  intro j _
  apply (workspace s).smul_mem
  apply register_mem
  exact List.mem_map_of_mem (by simp [p] : (i,j) ∈ p)

noncomputable def degreeTwo (ι : Type*) : Poly ι →ₗ[ℝ] Poly ι := homogeneousComponent 2

theorem image_workspace_degreeTwo {ι : Type*} (s : List (Poly ι)) {p : Poly ι}
    (hp : p ∈ workspace s) :
    degreeTwo ι p ∈ Submodule.span ℝ {q | q ∈ s.map (degreeTwo ι)} := by
  let V := Submodule.span ℝ {q | q ∈ s.map (degreeTwo ι)}
  have hV : workspace s ≤ V.comap (degreeTwo ι) := by
    apply Submodule.span_le.mpr
    intro a ha
    change degreeTwo ι a ∈ V
    rcases ha with (ha | ⟨j,rfl⟩) | ha
    · rw [show a=1 from ha,degreeTwo,homogeneousComponent_eq_zero _ _ (by simp)]
      exact V.zero_mem
    · rw [degreeTwo,homogeneousComponent_eq_zero _ _ (by simp)]
      exact V.zero_mem
    · exact Submodule.subset_span (List.mem_map_of_mem ha)
  exact hV hp

/-- A single multiplication register contributes at most one dimension
after discarding the affine part. This lower bound works for any number
and degree of earlier non-bilinear intermediate registers. -/
theorem lengthScore_lower_of_independent_degreeTwo {ι Ω : Type*} [Fintype Ω]
    {f : Ω → Poly ι} (hex : ∃ n, CanCompute f n)
    (hli : LinearIndependent ℝ (fun i => degreeTwo ι (f i))) :
    Fintype.card Ω ≤ lengthScore f := by
  classical
  obtain ⟨s,_,hs,hf⟩ := lengthScore_achieved hex
  let w : Finset (Poly ι) := (s.map (degreeTwo ι)).toFinset
  have he : range (fun i => degreeTwo ι (f i)) ⊆ Submodule.span ℝ (w : Set (Poly ι)) := by
    rintro _ ⟨i,rfl⟩
    have hw : (w : Set (Poly ι))={q | q ∈ s.map (degreeTwo ι)} := by
      ext q
      simp [w]
    rw [hw]
    exact image_workspace_degreeTwo s (hf i)
  have hcard := linearIndependent_le_span' (fun i => degreeTwo ι (f i)) hli (w : Set (Poly ι)) he
  have hw : Fintype.card Ω ≤ w.card := by simpa using hcard
  exact hw.trans (by simpa [w,hs] using List.toFinset_card_le (s.map (degreeTwo ι)))

#print axioms arrayOutput_computable
#print axioms lengthScore_lower_of_independent_degreeTwo

end KruskalLength
