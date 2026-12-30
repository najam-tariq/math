import NT.MathematicalPhysics.ExternalPotentials.TraceDerivative
import NT.MathematicalPhysics.ExternalPotentials.WickMatchings
import Mathlib.Data.Fin.Tuple.Basic

namespace KontsevichExternal

open KontsevichPotential MvPolynomial Matrix
open scoped NNReal Matrix BigOperators

noncomputable section

variable {ι R : Type*} [Fintype ι] [AddCommMonoid R]

theorem sum_fn_succ {k : ℕ} (F : (Fin (k+1) → ι) → R) :
    (∑ q, F q) = ∑ x : ι, ∑ q : Fin k → ι, F (Fin.cons x q) := by
  calc
    _ = ∑ q : ι × (Fin k → ι), F (Fin.cons q.1 q.2) :=
      (Fin.consEquiv (fun _ : Fin (k+1) => ι)).sum_comp F |>.symm
    _ = _ := Fintype.sum_prod_type (fun q : ι × (Fin k → ι) => F (Fin.cons q.1 q.2))

theorem sum_fn_zero (F : (Fin 0 → ι) → R) :
    (∑ q, F q) = F Fin.elim0 := by
  letI : Unique (Fin 0 → ι) := ⟨⟨Fin.elim0⟩,fun _ => funext fun i => Fin.elim0 i⟩
  rw [Fintype.sum_unique]
  rfl

variable {n : ℕ}

def cycleEdge (z : Fin 5 → Fin n) (i : Fin 5) : Fin n × Fin n := (z i,z (i+1))

theorem tracePower_five_word (n : ℕ) :
    tracePower n 5 = ∑ z : Fin 5 → Fin n, entryWord (cycleEdge z) (List.finRange 5) := by
  simp only [sum_fn_succ,sum_fn_zero]
  have h (a b c d e : Fin n) :
      entryWord (cycleEdge (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e Fin.elim0))))))
        (List.finRange 5) =
        hermitianEntry a b*hermitianEntry b c*hermitianEntry c d*hermitianEntry d e*
          hermitianEntry e a := by
    change hermitianEntry a b*(hermitianEntry b c*(hermitianEntry c d*
      (hermitianEntry d e*(hermitianEntry e a*1))))=_
    ring
  simp only [h]
  unfold tracePower
  have hpow : (hermitianPoly n)^5 =
      hermitianPoly n*(hermitianPoly n*(hermitianPoly n*(hermitianPoly n*hermitianPoly n))) := by
    noncomm_ring
  rw [hpow]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,hermitianPoly,Matrix.of_apply,
    Finset.mul_sum,mul_assoc]

/-- The permutation giving the next entry position along either fifth trace. -/
def doubleFifthCycle : Fin 10 → Fin 10 :=
  fun x => Fin.addCases (motive := fun _ => Fin 10) (fun i : Fin 5 => Fin.castAdd 5 (i+1))
    (fun i : Fin 5 => Fin.natAdd 5 (i+1)) x

@[simp] theorem doubleFifthCycle_left (i : Fin 5) :
    doubleFifthCycle (Fin.castAdd 5 i)=Fin.castAdd 5 (i+1) := by
  simp [doubleFifthCycle]

@[simp] theorem doubleFifthCycle_right (i : Fin 5) :
    doubleFifthCycle (Fin.natAdd 5 i)=Fin.natAdd 5 (i+1) := by
  simp only [doubleFifthCycle,Fin.addCases_right]

def doubleCycleEdge (z : Fin 10 → Fin n) (i : Fin 10) : Fin n × Fin n :=
  (z i,z (doubleFifthCycle i))

theorem doubleCycleEdge_split_word (f g : Fin 5 → Fin n) :
    entryWord (doubleCycleEdge (Fin.append f g)) (List.finRange 10) =
      entryWord (cycleEdge f) (List.finRange 5) * entryWord (cycleEdge g) (List.finRange 5) := by
  have h : List.finRange 10 =
      (List.finRange 5).map (Fin.castAdd 5) ++ (List.finRange 5).map (Fin.natAdd 5) := by decide
  rw [h]
  simp only [entryWord,cycleEdge,doubleCycleEdge,List.map_map,List.map_append,List.prod_append,
    Function.comp_def,doubleFifthCycle_left,doubleFifthCycle_right,Fin.append_left,Fin.append_right]

/-- Expand both traces with independent vertex indices, allowing every
assignment, including coincidences between the two traces. -/
theorem tracePower_fifth_square_word (n : ℕ) :
    tracePower n 5 ^ 2 =
      ∑ z : Fin 10 → Fin n, entryWord (doubleCycleEdge z) (List.finRange 10) := by
  rw [pow_two,tracePower_five_word]
  calc
    _ = ∑ f : Fin 5 → Fin n, ∑ g : Fin 5 → Fin n,
        entryWord (cycleEdge f) (List.finRange 5) * entryWord (cycleEdge g) (List.finRange 5) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = ∑ p : (Fin 5 → Fin n) × (Fin 5 → Fin n),
        entryWord (doubleCycleEdge (Fin.append p.1 p.2)) (List.finRange 10) := by
      simp only [doubleCycleEdge_split_word,Fintype.sum_prod_type]
    _ = _ := (Fin.appendEquiv (α := Fin n) 5 5).sum_comp
        (fun z => entryWord (doubleCycleEdge z) (List.finRange 10))

/-- The 945 Wick matchings of the ten ordered edge occurrences. -/
def doubleFifthMatchings : List (List (Fin 10 × Fin 10)) :=
  pairingPlans 11 (List.finRange 10)

theorem wick_fifth_trace_square_expanded (lam : Fin n → ℝ≥0) :
    wick (coordinateVariance lam) (tracePower n 5 ^ 2) =
      ∑ z : Fin 10 → Fin n, (doubleFifthMatchings.map
        (fun m => pairingProduct lam (doubleCycleEdge z) m)).sum := by
  rw [tracePower_fifth_square_word,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  exact wick_entryWord_by_pairings lam (doubleCycleEdge z) 11 (List.finRange 10) (by decide)

#print axioms wick_fifth_trace_square_expanded

#print axioms tracePower_five_word

end
end KontsevichExternal
