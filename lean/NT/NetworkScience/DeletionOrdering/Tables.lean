import Mathlib

open Finset
open scoped BigOperators

namespace Newman
noncomputable section

abbrev Type3 := Fin 3
abbrev Table := Type3 → Type3 → ℝ

def excess : Type3 → ℕ := ![0,2,4]
def degree (i : Type3) : ℕ := excess i + 1

def marginal : Type3 → ℝ := ![8/20,11/20,1/20]
def vertex : Type3 → ℝ := ![120/178,55/178,3/178]

def minusNumerator : Type3 → Type3 → ℕ :=
  ![![10,389,1],![389,160,1],![1,1,48]]

def plusNumerator : Type3 → Type3 → ℕ :=
  ![![8300,10662,1038],![10662,15410,1428],![1038,1428,34]]

def disassortative : Table := fun i j => (minusNumerator i j : ℝ) / 1000
def assortative : Table := fun i j => (plusNumerator i j : ℝ) / 50000

def independent : Table := fun i j => marginal i * marginal j

def mean : ℝ := ∑ i, marginal i * (excess i : ℝ)
def variance : ℝ := (∑ i, marginal i * (excess i : ℝ)^2) - mean^2
def moment (E : Table) : ℝ := ∑ i, ∑ j, (excess i:ℝ)*(excess j:ℝ)*E i j
def covariance (E : Table) : ℝ := moment E - mean^2
def pearson (E : Table) : ℝ := covariance E / variance

def jointLaw (E : Table) : Prop :=
  (∀ i j, E i j = E j i) ∧ (∀ i j, 0 < E i j) ∧ (∀ i, ∑ j, E i j = marginal i)

lemma marginal_pos (i : Type3) : 0 < marginal i := by
  fin_cases i <;> norm_num [marginal]

lemma marginal_sum : ∑ i, marginal i = 1 := by
  norm_num [Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,marginal]

lemma vertex_pos (i : Type3) : 0 < vertex i := by
  fin_cases i <;> norm_num [vertex]

lemma vertex_sum : ∑ i, vertex i = 1 := by
  norm_num [Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,vertex]

lemma vertex_from_stubs (i : Type3) :
    vertex i = (marginal i/(degree i:ℝ))/(∑ j, marginal j/(degree j:ℝ)) := by
  fin_cases i <;> norm_num [Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,vertex,marginal,degree,excess]

lemma disassortative_law : jointLaw disassortative := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [disassortative,minusNumerator]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [disassortative,minusNumerator]
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,disassortative,minusNumerator,marginal]

lemma assortative_law : jointLaw assortative := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [assortative,plusNumerator]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [assortative,plusNumerator]
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,assortative,plusNumerator,marginal]

lemma variance_value : variance = 131/100 := by
  norm_num [variance, mean, Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail, excess, marginal]

lemma mean_value : mean = 13/10 := by
  norm_num [mean,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,excess,marginal]

lemma cov_minus : covariance disassortative = -133/500 := by
  norm_num [covariance,moment,mean_value,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,excess,disassortative,minusNumerator]

lemma cov_plus : covariance assortative = 133/12500 := by
  norm_num [covariance,moment,mean_value,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,excess,assortative,plusNumerator]

lemma pearson_minus : pearson disassortative = -133/655 := by
  norm_num [pearson,cov_minus,variance_value]

lemma pearson_plus : pearson assortative = 133/16375 := by
  norm_num [pearson,cov_plus,variance_value]

def direction : Table := fun i j => (disassortative i j - independent i j) / (-133/500)

def mixingLine (r : ℝ) : Table :=
  fun i j => independent i j + r * variance * direction i j

lemma direction_symm (i j : Type3) : direction i j = direction j i := by
  rw [direction,direction,disassortative_law.1 i j]
  unfold independent
  rw [mul_comm (marginal i) (marginal j)]

lemma direction_zero_row (i : Type3) : ∑ j, direction i j = 0 := by
  simp only [direction,independent,← Finset.sum_div,Finset.sum_sub_distrib,disassortative_law.2.2 i]
  rw [← Finset.mul_sum,marginal_sum,mul_one,sub_self,zero_div]

lemma direction_normalized : moment direction = 1 := by
  norm_num [moment,direction,independent,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail, excess, marginal,
    disassortative,minusNumerator]

lemma minus_on_line : mixingLine (pearson disassortative) = disassortative := by
  funext i j
  rw [pearson_minus]
  unfold mixingLine direction
  rw [variance_value]
  ring

lemma plus_on_line : mixingLine (pearson assortative) = assortative := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mixingLine,pearson_plus,variance_value,direction,independent,marginal,
      assortative,plusNumerator,disassortative,minusNumerator]

lemma plus_entry_bound (i j : Type3) : assortative i j ≤ (26/25) * independent i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [assortative,plusNumerator,independent,marginal]

/-- Both positively supported endpoints have the same vertex-degree
distribution and sit on a single Pearson-normalized Eq. (35) line. -/
theorem exact_mixing_law :
    jointLaw disassortative ∧ jointLaw assortative ∧
    pearson disassortative < 0 ∧ 0 < pearson assortative ∧
    (∀ i j, direction i j = direction j i) ∧
    (∀ i, ∑ j, direction i j = 0) ∧ moment direction = 1 ∧
    mixingLine (pearson disassortative) = disassortative ∧
    mixingLine (pearson assortative) = assortative ∧
    (∀ i, vertex i = (marginal i/(degree i:ℝ))/(∑ j, marginal j/(degree j:ℝ))) :=
  ⟨disassortative_law,assortative_law,by norm_num [pearson_minus],by norm_num [pearson_plus],
    direction_symm,direction_zero_row,direction_normalized,minus_on_line,plus_on_line,vertex_from_stubs⟩

#print axioms exact_mixing_law

end
end Newman
