/- Frozen reference for family 011. Keep separate from the candidate import graph. -/
import NT.PolynomialTheory.Loewner.Statement
import NT.PolynomialTheory.Loewner.Arithmetic

open Finset Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace BBLLoewner

def A : Matrix (Fin 2) (Fin 2) ℂ := !![2,1;1,2]
def B : Matrix (Fin 2) (Fin 2) ℂ := !![3,-2;-2,3]

theorem A_posDef : A.PosDef := by
  let u : Fin 2 → ℂ := ![1,1]
  have he : A = 1+vecMulVec u (star u) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,u,vecMulVec_apply,Matrix.one_apply] <;> norm_num
  rw [he]
  exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_vecMulVec_self_star u)

theorem B_posDef : B.PosDef := by
  let u : Fin 2 → ℂ := ![1,-1]
  let K := vecMulVec u (star u)
  have he : B = 1+K+K := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B,K,u,vecMulVec_apply,Matrix.one_apply] <;> ring
  rw [he]
  have hp : K.PosSemidef := Matrix.posSemidef_vecMulVec_self_star u
  exact (Matrix.PosDef.one.add_posSemidef hp).add_posSemidef hp

theorem A_not_le_B : ¬ A ≤ B := by
  intro h
  have hp := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg (![1,1] : Fin 2 → ℂ)
  have hn := (Complex.nonneg_iff.mp hp).1
  norm_num [A,B,dotProduct,Matrix.mulVec,Matrix.sub_apply,Pi.star_apply,Fin.sum_univ_two] at hn

private def subsets : Finset (Finset (Fin 2)) :=
  {∅,{0},{1},{0,1}}

private theorem all_subsets : (univ : Finset (Finset (Fin 2))) = subsets := by decide

def masses (a b c : ℝ) (S : Finset (Fin 2)) : ℝ :=
  if S.card=0 then a else if S.card=1 then b else c

def law (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+2*b+c=1) : SubsetLaw 2 where
  mass := masses a b c
  nonnegative S := by
    unfold masses
    split
    · exact ha
    · split
      · exact hb
      · exact hc
  normalized := by
    rw [all_subsets]
    have hn₀ : (∅ : Finset (Fin 2)) ∉ ({ {0}, {1}, {0,1} } : Finset (Finset (Fin 2))) := by decide
    have hn₁ : ({0} : Finset (Fin 2)) ∉ ({ {1}, {0,1} } : Finset (Finset (Fin 2))) := by decide
    have hn₂ : ({1} : Finset (Fin 2)) ∉ ({ {0,1} } : Finset (Finset (Fin 2))) := by decide
    simp [subsets,Finset.sum_insert,hn₀,hn₁,hn₂,masses,show (0 : Fin 2) ≠ 1 by decide]
    linarith

noncomputable def lawA : SubsetLaw 2 := law (1/8) (2/8) (3/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
noncomputable def lawB : SubsetLaw 2 := law (1/12) (3/12) (5/12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem law_evaluation (a b c : ℝ) (ha hb hc) (h) (z : Fin 2 → ℂ) :
    (law a b c ha hb hc h).generating z =
      (a : ℂ)+(b : ℂ)*z 0+(b : ℂ)*z 1+(c : ℂ)*z 0*z 1 := by
  unfold SubsetLaw.generating
  rw [all_subsets]
  have hn₀ : (∅ : Finset (Fin 2)) ∉ ({ {0}, {1}, {0,1} } : Finset (Finset (Fin 2))) := by decide
  have hn₁ : ({0} : Finset (Fin 2)) ∉ ({ {1}, {0,1} } : Finset (Finset (Fin 2))) := by decide
  have hn₂ : ({1} : Finset (Fin 2)) ∉ ({ {0,1} } : Finset (Finset (Fin 2))) := by decide
  simp [subsets,law,masses,Finset.sum_insert,hn₀,hn₁,hn₂,Finset.prod_insert,
    show (0 : Fin 2) ≠ 1 by decide]
  ring

theorem lawA_eval (z : Fin 2 → ℂ) : lawA.generating z = PA (z 0) (z 1) := by
  unfold lawA PA
  rw [law_evaluation]
  push_cast
  ring

theorem lawB_eval (z : Fin 2 → ℂ) : lawB.generating z = PB (z 0) (z 1) := by
  unfold lawB PB
  rw [law_evaluation]
  push_cast
  ring

noncomputable def PA_SR : SR 2 := ⟨lawA,fun z hz => by
  rw [lawA_eval]
  exact (inputs_nonvanishing _ _ (hz 0) (hz 1)).1⟩

noncomputable def PB_SR : SR 2 := ⟨lawB,fun z hz => by
  rw [lawB_eval]
  exact (inputs_nonvanishing _ _ (hz 0) (hz 1)).2⟩

theorem determinant_A (z : Fin 2 → ℂ) : determinantGenerating A z = PA (z 0) (z 1) := by
  simp only [determinantGenerating, Matrix.det_fin_two, Matrix.add_apply, Matrix.mul_diagonal]
  norm_num [PA,A,Matrix.one_apply,show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide]
  ring

theorem determinant_B (z : Fin 2 → ℂ) : determinantGenerating B z = PB (z 0) (z 1) := by
  simp only [determinantGenerating, Matrix.det_fin_two, Matrix.add_apply, Matrix.mul_diagonal]
  norm_num [PB,B,Matrix.one_apply,show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide]
  ring

theorem laws_distinct : PA_SR ≠ PB_SR := by
  intro h
  have he := congrArg (fun L : SR 2 => L.val.generating (fun _ => 0)) h
  change lawA.generating (fun _ => 0) = lawB.generating (fun _ => 0) at he
  rw [lawA_eval,lawB_eval] at he
  have hr := congrArg Complex.re he
  norm_num [PA,PB,Complex.div_re] at hr

theorem actual_one_step : ProperPosition PA_SR PB_SR := by
  intro z hz w hw
  change lawB.generating z + w * lawA.generating z ≠ 0
  rw [lawB_eval,lawA_eval]
  exact one_step_proper_position _ _ _ (hz 0) (hz 1) hw

theorem question41_false : ¬ Question41 := by
  intro h
  apply A_not_le_B
  refine h 2 A B PA_SR PB_SR A_posDef.posSemidef B_posDef.posSemidef ?_ ?_ (order_of_proper actual_one_step)
  · exact fun z => (lawA_eval z).trans (determinant_A z).symm
  · exact fun z => (lawB_eval z).trans (determinant_B z).symm

#print axioms laws_distinct
#print axioms question41_false

end BBLLoewner
