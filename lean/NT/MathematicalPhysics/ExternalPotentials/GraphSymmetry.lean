import NT.MathematicalPhysics.ExternalPotentials.GraphPermutations
import NT.MathematicalPhysics.ExternalPotentials.GraphCompactData
import NT.MathematicalPhysics.ExternalPotentials.FastPolynomialSum

namespace KontsevichExternal

open NatPolynomialCheck
open scoped NNReal BigOperators

noncomputable section

variable {s : ℕ}

def threeKinds : List ℕ := List.range' 1 11
def fiveKinds : List ℕ := List.range' 12 6
def shapeWeight (k : ℕ) : ℕ := graphCounts[k]?.getD 0

def graphAt (hs : 0<s) (x : Fin s → ℂ) (k : ℕ) : ℂ :=
  ((graphShape k).map fun e => edgeRationalFactor x (decodeEdge hs e)).prod

def graphFamilyAt (hs : 0<s) (K : List ℕ) (x : Fin s → ℂ) : ℂ :=
  ((K.map fun k => (shapeWeight k:ℂ)*graphAt hs x k)).sum

/-- Normalize the symmetric edge words by their canonical sorted edge
lists, combining multiplicities without expanding any rational factor. -/
def symmetricCodes (hs : 0<s) (K : List ℕ) : Poly :=
  fastSum (K.flatMap fun k => (facePermutations s).map fun p =>
    [(sortGraphEdges ((graphShape k).map (edgePermute hs p)),shapeWeight k)])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem compactThree_checked :
    symmetricCodes (by decide : 0<3) threeKinds=compactGraphsThree := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem compactFive_checked :
    symmetricCodes (by decide : 0<5) fiveKinds=compactGraphsFive := by decide +kernel

private theorem list_sum_flat {α β : Type*} (l : List α) (g : α → List β) (f : β → ℂ) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem list_sum_exchange {α β : Type*} [Fintype β] (l : List α) (f : α → β → ℂ) :
    ((l.map (fun x => ∑ y, f x y)).sum) = ∑ y, (l.map (fun x => f x y)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons,List.sum_cons,ih]; simp [Finset.sum_add_distrib]

theorem eval_symmetricCodes (hs : 0<s) (hl : s≤5) (K : List ℕ) (x : Fin s → ℂ) :
    eval (fun e => edgeRationalFactor x (decodeEdge hs e)) (symmetricCodes hs K) =
      ∑ σ : Equiv.Perm (Fin s), graphFamilyAt hs K (x ∘ σ) := by
  rw [symmetricCodes,eval_fastSum,list_sum_flat]
  unfold graphFamilyAt
  rw [← list_sum_exchange]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  simp only [List.map_map,Function.comp_def]
  rw [facePermutations_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [eval,evalTerm,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero]
  have hp := (sortGraphEdges_perm ((graphShape k).map (edgePermute hs (permWord σ)))).map
    (fun e => edgeRationalFactor x (decodeEdge hs e))
  rw [hp.prod_eq,graphAt,List.map_map]
  congr 2
  apply List.map_congr_left
  intro e _
  exact pairFactor_edgePermute hs hl x σ e

theorem graphPartition_eq_graphAt {n : ℕ} (lam : Fin n → ℝ≥0)
    (h : ∀ i, 0<lam i) (hs : 0<s) (k : ℕ) (hk : graphSize k=s) :
    graphPartition lam k = ∑ z : Fin s → Fin n, graphAt hs (inversePrecision lam ∘ z) k := by
  subst s
  unfold graphPartition
  apply Finset.sum_congr rfl
  intro z _
  unfold graphAt
  apply congrArg List.prod
  apply List.map_congr_left
  intro e _
  exact entryCovariance_inversePair lam h _ _

theorem sum_labels_symmetricCodes {n : ℕ} (lam : Fin n → ℝ≥0)
    (h : ∀ i, 0<lam i) (hs : 0<s) (hl : s≤5) (K : List ℕ)
    (hK : ∀ k ∈ K, graphSize k=s) :
    (∑ z : Fin s → Fin n,
      eval (fun e => edgeRationalFactor (inversePrecision lam ∘ z) (decodeEdge hs e))
        (symmetricCodes hs K)) =
      (s.factorial:ℂ)*((K.map (fun k => (shapeWeight k : ℂ)*graphPartition lam k)).sum) := by
  simp_rw [eval_symmetricCodes hs hl]
  change (∑ z : Fin s → Fin n, ∑ σ : Equiv.Perm (Fin s),
    (fun w => graphFamilyAt hs K (inversePrecision lam ∘ w)) (z ∘ σ)) = _
  rw [sum_over_permuted_faces (s:=s) (n:=n) (fun w => graphFamilyAt hs K (inversePrecision lam ∘ w))]
  congr 1
  unfold graphFamilyAt
  rw [← list_sum_exchange]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  rw [graphPartition_eq_graphAt lam h hs k (hK k hk),Finset.mul_sum]

#print axioms eval_symmetricCodes
#print axioms sum_labels_symmetricCodes

end
end KontsevichExternal
