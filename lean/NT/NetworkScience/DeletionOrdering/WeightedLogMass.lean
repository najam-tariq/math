import NT.NetworkScience.DeletionOrdering.IncidenceCardinality
import NT.NetworkScience.DeletionOrdering.TableEntropy
import NT.NetworkScience.DeletionOrdering.UniformStirling

open Finset
open scoped BigOperators Classical Nat

namespace Newman
noncomputable section
namespace Match

variable {A I : Type*} [Fintype A] [Fintype I] [LinearOrder I]

def unnormalizedTableMass (color : A→I) (E : I→I→ℝ) (M : I→I→ℕ) : ℝ :=
  (Fintype.card (Full color M):ℝ)*tableWeight E M

lemma log_tableWeight (E : I→I→ℝ) (M : I→I→ℕ) (he : ∀ i j, 0<E i j) :
    Real.log (tableWeight E M) =
      (∑ z : I×I, (M z.1 z.2:ℝ)*Real.log (E z.1 z.2))/2 := by
  unfold tableWeight
  rw [Real.log_prod,Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro z _
    rw [Real.log_pow,Real.log_sqrt (he _ _).le]
    ring
  · exact fun z _ => pow_ne_zero _ (Real.sqrt_pos.mpr (he _ _)).ne'

/-- Exact logarithm of the unnormalized finite table mass. The only
row-dependent term is constant across the competing feasible tables. -/
theorem log_unnormalizedTableMass (color : A→I) (E : I→I→ℝ) (M : I→I→ℕ)
    (he : ∀ i j, 0<E i j) (p : Full color M) :
    Real.log (unnormalizedTableMass color E M) =
      (∑ i, Real.log ((Fintype.card (Row color i))!:ℝ)) -
        Real.log (((diagNorm M*offFactor M : ℕ):ℝ)) +
        (∑ z : I×I, (M z.1 z.2:ℝ)*Real.log (E z.1 z.2))/2 := by
  letI : Nonempty (Full color M) := ⟨p⟩
  have hcard : 0<(Fintype.card (Full color M):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm : 0<diagNorm M := Finset.prod_pos fun _ _ => Nat.mul_pos (by positivity) (Nat.factorial_pos _)
  have hoff : 0<offFactor M := Finset.prod_pos fun _ _ => Nat.factorial_pos _
  have hden : (0:ℝ)<((diagNorm M*offFactor M:ℕ):ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hnorm hoff)
  have hweight : 0<tableWeight E M := Finset.prod_pos fun z _ => pow_pos (Real.sqrt_pos.mpr (he _ _)) _
  have hcount : (Fintype.card (Full color M):ℝ)*((diagNorm M*offFactor M:ℕ):ℝ) =
      ∏ i, ((Fintype.card (Row color i))!:ℝ) := by
    exact_mod_cast realized_table_cardinality color M p
  have hlog := congrArg Real.log hcount
  rw [Real.log_mul hcard.ne' hden.ne',Real.log_prod (fun i _ =>
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))] at hlog
  unfold unnormalizedTableMass
  rw [Real.log_mul hcard.ne' hweight.ne',log_tableWeight E M he]
  linarith only [hlog]

/-- A feasible table is indexed by a bounded integer in each of its
cells. This gives a polynomial bound on the number of table values. -/
theorem feasibleTables_card_le (color : A→I) :
    (feasibleTables color).card ≤ (Fintype.card A+1)^(Fintype.card (I×I)) := by
  let S := feasibleTables color
  let lift (M : ↥S) : (I×I)→Fin (Fintype.card A+1) := fun z =>
    ⟨M.1 z.1 z.2, by
      obtain ⟨p,_,hp⟩ := Finset.mem_image.mp M.2
      rw [← hp]
      exact Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  have hinj : Function.Injective lift := by
    intro x y h
    apply Subtype.ext
    funext i j
    exact congrArg Fin.val (congrFun h (i,j))
  have hc := Fintype.card_le_of_injective lift hinj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at hc
  exact hc

#print axioms log_unnormalizedTableMass
#print axioms feasibleTables_card_le

end Match

namespace TableEntropy

variable {I : Type*} [Fintype I]

/-- Algebraic normalization of integer counts in the entropy term,
including at cells whose table count is zero. -/
theorem rescale_entropy (m : I→ℕ) (e : I→ℝ) (N : ℕ) (hN : 0<N)
    (he : ∀ i,0<e i) (hs : (∑ i,m i)=N) :
    (N:ℝ)*relativeEntropy (fun i => (m i:ℝ)/(N:ℝ)) e =
      (∑ i,(m i:ℝ)*Real.log (m i:ℝ)) -
        (N:ℝ)*Real.log (N:ℝ) - ∑ i,(m i:ℝ)*Real.log (e i) := by
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hm : (∑ i,(m i:ℝ))=(N:ℝ) := by exact_mod_cast hs
  unfold relativeEntropy
  rw [Finset.mul_sum,← hm,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,hm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : m i=0
  · simp [h]
  · have hp : (m i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
    rw [Real.log_div (div_ne_zero hp hn) (he i).ne',Real.log_div hp hn]
    field_simp <;> ring

#print axioms rescale_entropy

end TableEntropy
end
end Newman
