import NT.NetworkScience.DeletionOrdering.Protocols

open Set Finset
open scoped BigOperators

namespace Newman
noncomputable section

namespace Kernel

variable {I : Type*} [Fintype I]

/-- Probability that the stub selected from type i reaches a failed
branch, expressed in vertex-side probabilities. -/
def average (P : Kernel I) (u : I→Chance) (i : I) : ℝ :=
  ∑ j, P.entry i j * (u j:ℝ)

lemma average_mem (P : Kernel I) (u : I→Chance) (i : I) :
    P.average u i ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (P.entry_nonneg i j) (u j).2.1
  · unfold average
    rw [← P.row_sum i]
    exact Finset.sum_le_sum fun j _ => by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left (u j).2.2 (P.entry_nonneg i j))

def stubFromVertex (P : Kernel I) (u : I→Chance) (i : I) : Chance :=
  ⟨1-P.average u i,sub_nonneg.mpr (P.average_mem u i).2,sub_le_self _ (P.average_mem u i).1⟩

def vertexFromStub (k : I→ℕ) (s x : I→Chance) (i : I) : Chance :=
  ⟨1-(s i:ℝ)*success (k i) (x i),
    sub_nonneg.mpr (by
      calc
        _ ≤ (s i:ℝ)*1 := mul_le_mul_of_nonneg_left (success_mem _ _).2 (s i).2.1
        _ ≤ 1 := by simpa only [mul_one] using (s i).2.2),
    sub_le_self _ (mul_nonneg (s i).2.1 (success_mem _ _).1)⟩

lemma stub_eq_response (P : Kernel I) (k : I→ℕ) (s x : I→Chance) (i : I) :
    (P.stubFromVertex (vertexFromStub k s x) i:ℝ) = P.response k s x i := by
  change 1-∑ j, P.entry i j * (1-(s j:ℝ)*success (k j) (x j)) = _
  simp only [mul_sub,mul_one, Finset.sum_sub_distrib,P.row_sum,sub_sub_cancel,response,mul_assoc]

/-- Newman's Eq. (18), with site retention s and exact excess degree k.
An absent endpoint is an immediate failed branch. -/
def VertexEquation (P : Kernel I) (k : I→ℕ) (s u : I→Chance) : Prop :=
  ∀ i, (u i:ℝ) = (1-(s i:ℝ)) + (s i:ℝ)*(P.average u i)^(k i)

lemma vertex_equation_iff (P : Kernel I) (k : I→ℕ) (s u : I→Chance) :
    P.VertexEquation k s u ↔ vertexFromStub k s (P.stubFromVertex u) = u := by
  constructor
  · intro h
    funext i
    apply Subtype.ext
    change 1-(s i:ℝ)*success (k i) (1-P.average u i)=(u i:ℝ)
    rw [h i,success,sub_sub_cancel]
    ring
  · intro h i
    have hh := congrArg (fun q : I→Chance => (q i:ℝ)) h
    change 1-(s i:ℝ)*success (k i) (1-P.average u i)=(u i:ℝ) at hh
    rw [success,sub_sub_cancel] at hh
    rw [← hh]
    ring

def leastVertexFailure (P : Kernel I) (k : I→ℕ) (s : I→Chance) : I→Chance :=
  vertexFromStub k s (P.survival k s)

theorem least_vertex_failure (P : Kernel I) (k : I→ℕ) (s : I→Chance) :
    IsLeast {u | P.VertexEquation k s u} (P.leastVertexFailure k s) := by
  have hx : P.stubFromVertex (P.leastVertexFailure k s) = P.survival k s := by
    funext i
    apply Subtype.ext
    exact (P.stub_eq_response k s _ i).trans (P.survival_eq k s i).symm
  refine ⟨(P.vertex_equation_iff k s _).2 (by rw [hx]; rfl),?_⟩
  intro u hu i
  have hu' := (P.vertex_equation_iff k s u).1 hu
  have h : P.stubFromVertex u ≤ P.survival k s := by
    apply P.le_survival
    intro j
    rw [← P.stub_eq_response,hu']
  change 1-(s i:ℝ)*success (k i) (P.survival k s i) ≤ (u i:ℝ)
  rw [← hu']
  change _ ≤ 1-(s i:ℝ)*success (k i) (P.stubFromVertex u i)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (success_mono _ (h i)) (s i).2.1) 1

end Kernel

/-- The giant mass is precisely Eq. (19) evaluated at the least solution
of Eq. (18), with deletion counted as failure at the seed as well. -/
theorem giantMass_vertex_formula (P : Kernel Type3) (s : Type3→Chance) :
    giantMass P s = 1 - ∑ i, vertex i *
      ((1-(s i:ℝ))+(s i:ℝ)*(P.average (P.leastVertexFailure excess s) i)^degree i) := by
  have h (i : Type3) : P.average (P.leastVertexFailure excess s) i =
      1-(P.survival excess s i:ℝ) := by
    have he := P.stub_eq_response excess s (P.survival excess s) i
    change 1-P.average (P.leastVertexFailure excess s) i = _ at he
    rw [← P.survival_eq] at he
    linarith
  let f (i : Type3) := vertex i *
    ((1-(s i:ℝ))+(s i:ℝ)*(P.average (P.leastVertexFailure excess s) i)^degree i)
  change giantMass P s = 1-∑ i, f i
  calc
    giantMass P s = ∑ i, (vertex i-f i) := by
      unfold giantMass
      apply Finset.sum_congr rfl
      intro i _
      dsimp [f]
      rw [h,success]
      ring
    _ = 1-∑ i, f i := by rw [Finset.sum_sub_distrib,vertex_sum]

#print axioms Kernel.least_vertex_failure
#print axioms giantMass_vertex_formula

end
end Newman
