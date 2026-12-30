import NT.StatisticsAndLearning.LeastAngleRegression.LocalWitness

namespace LastLasso

open Finset Set
open scoped BigOperators Matrix

noncomputable section

/-- A principal Gram system with coefficients forced to vanish off S. -/
def PrincipalSystem (S : Finset (Fin 4)) (u b : Four) : Prop :=
  (∀ i ∈ S, gramMul b i=u i) ∧ (∀ i ∉ S, b i=0)

def cut (S : Finset (Fin 4)) (i : Fin 4) (a : ℝ) : ℝ := if i∈S then a else 0

def schur (S : Finset (Fin 4)) : ℝ :=
  1-cut S 0 (9/25)-cut S 1 (9/25)-cut S 2 (1/25)

theorem schur_pos (S : Finset (Fin 4)) : 0<schur S := by
  unfold schur cut
  split <;> split <;> split <;> norm_num

def principalLast (S : Finset (Fin 4)) (u : Four) : ℝ :=
  cut S 3 ((u 3-cut S 0 ((3/5:ℝ)*u 0)-cut S 1 ((3/5:ℝ)*u 1)-
    cut S 2 ((1/5:ℝ)*u 2))/schur S)

def principal (S : Finset (Fin 4)) (u : Four) : Four :=
  let z := principalLast S u
  ![cut S 0 (u 0-(3/5:ℝ)*z),cut S 1 (u 1-(3/5:ℝ)*z),
    cut S 2 (u 2-(1/5:ℝ)*z),z]

theorem principal_solves (S : Finset (Fin 4)) (u : Four) : PrincipalSystem S u (principal S u) := by
  constructor
  · intro i hi
    fin_cases i
    · change (0:Fin 4)∈S at hi
      simp [gramMul,principal,cut,hi]
    · change (1:Fin 4)∈S at hi
      simp [gramMul,principal,cut,hi]
    · change (2:Fin 4)∈S at hi
      simp [gramMul,principal,cut,hi]
    · change (3:Fin 4)∈S at hi
      simp only [gramMul,principal,Matrix.cons_val_zero,Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three]
      change (3/5:ℝ)*cut S 0 (u 0-(3/5:ℝ)*principalLast S u)+
        (3/5:ℝ)*cut S 1 (u 1-(3/5:ℝ)*principalLast S u)+
        (1/5:ℝ)*cut S 2 (u 2-(1/5:ℝ)*principalLast S u)+principalLast S u=u 3
      have hz : schur S * principalLast S u =
          u 3-cut S 0 ((3/5:ℝ)*u 0)-cut S 1 ((3/5:ℝ)*u 1)-cut S 2 ((1/5:ℝ)*u 2) := by
        simp only [principalLast,cut,if_pos hi]
        field_simp [(schur_pos S).ne']
      by_cases h0 : (0:Fin 4)∈S <;> by_cases h1 : (1:Fin 4)∈S <;>
        by_cases h2 : (2:Fin 4)∈S <;>
        norm_num [schur,cut,h0,h1,h2] at hz ⊢ <;> linarith only [hz]
  · intro i hi
    fin_cases i
    · change (0:Fin 4)∉S at hi
      simp [principal,cut,hi]
    · change (1:Fin 4)∉S at hi
      simp [principal,cut,hi]
    · change (2:Fin 4)∉S at hi
      simp [principal,cut,hi]
    · change (3:Fin 4)∉S at hi
      simp [principal,principalLast,cut,hi]

private theorem gram_sub (b c : Four) :
    gramMul (b-c)=gramMul b-gramMul c := by
  funext i
  fin_cases i <;> simp [gramMul] <;> ring

private theorem design_energy (b : Four) :
    (∑ i,b i*gramMul b i)=sqNorm5 (fit design b) := by
  simp_rw [← design_gram, mul_comm (b _) (correlation design _ _)]
  rw [← cross_term]
  simp [sqNorm5,pow_two]

theorem principal_unique {S : Finset (Fin 4)} {u b c : Four}
    (hb : PrincipalSystem S u b) (hc : PrincipalSystem S u c) : b=c := by
  have he : (∑ i,(b-c) i*gramMul (b-c) i)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i∈S
    · simp [gram_sub,hb.1 i hi,hc.1 i hi]
    · simp [hb.2 i hi,hc.2 i hi]
  rw [design_energy] at he
  have hh : fit design (b-c)=fit design 0 := by
    funext i
    have hle : (fit design (b-c) i)^2 ≤ sqNorm5 (fit design (b-c)) :=
      Finset.single_le_sum (f:=fun j => (fit design (b-c) j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [he] at hle
    have hz : fit design (b-c) i=0 := by nlinarith only [hle,sq_nonneg (fit design (b-c) i)]
    simpa [fit] using hz
  exact sub_eq_zero.mp (design_full_rank hh)

theorem principal_linearity (S : Finset (Fin 4)) (u v : Four) (a : ℝ) :
    principal S (u-a•v) = principal S u-a•principal S v := by
  have hlin (b c : Four) :
      gramMul (b-a•c)=gramMul b-a•gramMul c := by
    funext i
    fin_cases i <;> simp [gramMul,Pi.smul_apply,smul_eq_mul] <;> ring
  apply principal_unique (principal_solves _ _)
  refine ⟨?_,?_⟩
  · intro i hi
    simp [hlin,(principal_solves S u).1 i hi,(principal_solves S v).1 i hi]
  · intro i hi
    simp [(principal_solves S u).2 i hi,(principal_solves S v).2 i hi]

theorem principal_continuous (S : Finset (Fin 4)) : Continuous (principal S) := by
  have hc (i : Fin 4) : Continuous (cut S i) := by
    change Continuous (fun a : ℝ => if i∈S then a else 0)
    by_cases h : i∈S
    · simpa only [if_pos h] using (continuous_id : Continuous (id : ℝ→ℝ))
    · simpa only [if_neg h] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  have hz : Continuous (principalLast S) := by
    unfold principalLast
    fun_prop
  apply continuous_pi
  intro i
  fin_cases i <;> simp [principal] <;> fun_prop

#print axioms principal_solves
#print axioms principal_unique
#print axioms principal_linearity

end
end LastLasso
