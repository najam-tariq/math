/- Frozen reference for family 048. Keep separate from the candidate import graph. -/
import NT.Optimization.InfiniteReflections.Counterexample
import Mathlib.LinearAlgebra.AffineSpace.Independent

namespace GaoHan

open Set Finset Metric Filter
open scoped ContDiff

noncomputable section

abbrev Labels := Option Slot

def sourceR (p : Labels → E) (worst : Labels) : E :=
  let c := (1/3:ℝ) • ∑ j ∈ Finset.univ.erase worst, p j
  c + (c - p worst)

def IsWorst (f : E → ℝ) (p : Labels → E) (worst : Labels) : Prop :=
  ∀ j, f (p j) ≤ f (p worst)

/-- Gao–Han §1, step 2 in three dimensions, with ordinary reflection
coefficient one. Best, next-worst and worst are three distinct labels. -/
def DirectBranch (f : E → ℝ) (p q : Labels → E) : Prop :=
  ∃ best nextWorst worst : Labels, best ≠ nextWorst ∧ best ≠ worst ∧ nextWorst ≠ worst ∧
    (∀ j, f (p best) ≤ f (p j)) ∧ IsWorst f p worst ∧
    (∀ j, j ≠ worst → f (p j) ≤ f (p nextWorst)) ∧
    f (p best) ≤ f (sourceR p worst) ∧ f (sourceR p worst) < f (p nextWorst) ∧
    q = Function.update p worst (sourceR p worst)

theorem strictDirect_is_source {f : E → ℝ} {p q : Slot → E} {i : Slot}
    (h : StrictDirect f p q i) :
    DirectBranch f (anchored p) (anchored q) := by
  obtain ⟨hbest,hworst,⟨j,hj,hnext,hl,hu⟩,hstep⟩ := h
  have hR : sourceR (anchored p) (some i) = sourceReflect p i := rfl
  refine ⟨none, some j, some i, by simp, by simp, by simpa using hj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    cases l with
    | none => rfl
    | some k => exact (hbest k).le
  · intro l
    cases l with
    | none => exact (hbest i).le
    | some k =>
      by_cases hk : k=i
      · subst k; exact le_rfl
      · exact (hworst k hk).le
  · intro l hl'
    cases l with
    | none => exact (hbest j).le
    | some k => exact hnext k (fun e=>hl' (congrArg some e))
  · rw [hR]
    exact hl.le
  · rw [hR]
    exact hu
  · rw [hR,hstep]
    funext l
    cases l with
    | none => simp [anchored]
    | some k =>
      by_cases hk : k=i
      · subst k; simp [anchored]
      · simp [anchored,hk]

theorem anchored_initial_affineIndependent (w : Word) :
    AffineIndependent ℝ (anchored (tetra w 0)) := by
  rw [zero_tetra,affineIndependent_iff_of_fintype]
  intro c hsum hc
  rw [Finset.weightedVSub_eq_linear_combination _ hsum] at hc
  have hsum' : c none + ∑ j : Slot, c (some j) = 0 := by
    simpa only [Fintype.sum_option] using hsum
  have hcoef : coordMap (fun j=>c (some j))=coordMap 0 := by
    have hx := hc
    rw [Fintype.sum_option] at hx
    simpa [anchored,coordMap_apply] using hx
  have he := coordMap_injective hcoef
  have hzero (j : Slot) : c (some j)=0 := congrFun he j
  intro i
  cases i with
  | none => simpa [hzero] using hsum'
  | some j => exact hzero j

theorem anchored_diam (w : Word) (n : ℕ) :
    Metric.diam (range (anchored (tetra w n))) = 1 := by
  have hd (p q : Labels) (h : p ≠ q) :
      dist (anchored (tetra w n) p) (anchored (tetra w n) q)=1 := by
    cases p <;> cases q
    · exact (h rfl).elim
    · simp [anchored, dist_zero_left,tetra_unit]
    · simp [anchored, dist_zero_right,tetra_unit]
    · exact tetra_dist w n (fun e=>h (congrArg some e))
  apply le_antisymm
  · refine diam_le_of_forall_dist_le (by norm_num) ?_
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    by_cases h : i=j
    · subst j; simp
    · exact (hd i j h).le
  · rw [←hd none (some 0) (by simp)]
    exact dist_le_diam_of_mem (Set.finite_range _).isBounded
      (mem_range_self _) (mem_range_self _)

/-- The dimension-three direct-branch implication of the unnumbered
conjecture: no continuous convex objective with the specified initial
sublevel can have an infinite run consisting solely of direct reflections. -/
def ConvexFinitenessThree : Prop :=
  ∀ (f : E → ℝ) (p : ℕ → Labels → E) (worst : Labels),
    Continuous f → ConvexOn ℝ Set.univ f → AffineIndependent ℝ (p 0) →
    IsWorst f (p 0) worst → Bornology.IsBounded {x | f x ≤ f (p 0 worst)} →
    ∃ n, ¬DirectBranch f (p n) (p (n+1))

/-- Exact direct reflections for all iterations, with the stronger
regularity and nonstationary-anchor assertions from the dossier. -/
theorem infinite_ordinary_run :
    ∃ (f : E → ℝ) (p : ℕ → Labels → E) (worst : Labels),
      ContDiff ℝ ∞ f ∧ StrongConvexOn Set.univ 1 f ∧ (∀ c : ℝ, Bornology.IsBounded {x | f x ≤ c}) ∧
      AffineIndependent ℝ (p 0) ∧ IsWorst f (p 0) worst ∧
      fderiv ℝ f 0 ≠ 0 ∧ (∀ n, p n none = 0 ∧ (∀ i ≠ none, f 0 < f (p n i))) ∧
      (∀ n, Metric.diam (range (p n)) = 1) ∧ ∀ n, DirectBranch f (p n) (p (n+1)) := by
  obtain ⟨f,hf,hc,hd,hb,w,_,_,hstep⟩ := infinite_strict_reflections
  refine ⟨f, (fun n=>anchored (tetra w n)), some (w 0), hf, hc, hb,
    anchored_initial_affineIndependent w, ?_, hd, ?_, anchored_diam w,
    (fun n=>strictDirect_is_source (hstep n))⟩
  · intro j
    cases j with
    | none => exact ((hstep 0).1 _).le
    | some i =>
      by_cases hi : i=w 0
      · subst i; exact le_rfl
      · exact ((hstep 0).2.1 i hi).le
  · intro n
    refine ⟨rfl,?_⟩
    intro i hi
    cases i with
    | none => exact (hi rfl).elim
    | some i => exact (hstep n).1 i

theorem gao_han_convex_finiteness_false : ¬ConvexFinitenessThree := by
  intro h
  obtain ⟨f,p,j,hf,hcv,hb,hi,hw,_,_,_,hrun⟩ := infinite_ordinary_run
  have hcv' : ConvexOn ℝ Set.univ f :=
    hcv.convexOn (fun r=>mul_nonneg (by norm_num) (sq_nonneg r))
  obtain ⟨n,hn⟩ := h f p j hf.continuous hcv' hi hw (hb (f (p 0 j)))
  exact hn (hrun n)

#print axioms infinite_ordinary_run
#print axioms gao_han_convex_finiteness_false
end
end GaoHan
