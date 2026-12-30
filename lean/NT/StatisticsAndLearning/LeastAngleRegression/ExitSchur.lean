import NT.StatisticsAndLearning.LeastAngleRegression.PerturbedGram

namespace LastLasso

open Finset
open scoped BigOperators Topology

noncomputable section

def exitVector (X : Predictors) (T : Finset (Fin 4)) (i : Fin 4) : Four :=
  let e : Four := Pi.single i 1
  e-principalAt X T (gramFor X e)

def exitSchur (X : Predictors) (T : Finset (Fin 4)) (i : Fin 4) : ℝ :=
  gramFor X (exitVector X T i) i

private theorem exitVector_on {X : Predictors} (hX : FullRank X) (T : Finset (Fin 4)) (i : Fin 4)
    {j : Fin 4} (hj : j∈T) : gramFor X (exitVector X T i) j=0 := by
  unfold exitVector
  rw [gramFor_sub,Pi.sub_apply,(principalAt_solves hX T _).1 j hj,sub_self]

private theorem exitVector_off {X : Predictors} (hX : FullRank X) (T : Finset (Fin 4)) (i : Fin 4)
    {j : Fin 4} (hj : j∉T) : exitVector X T i j=(Pi.single i (1:ℝ) : Four) j := by
  unfold exitVector
  rw [Pi.sub_apply,(principalAt_solves hX T _).2 j hj,sub_zero]

theorem exitVector_at {X : Predictors} (hX : FullRank X) {T : Finset (Fin 4)} {i : Fin 4}
    (hi : i∉T) : exitVector X T i i=1 := by
  rw [exitVector_off hX T i hi,Pi.single_eq_same]

private theorem sqNorm5_nonneg (z : Five) : 0≤sqNorm5 z :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem exitSchur_positive {X : Predictors} (hX : FullRank X) {T : Finset (Fin 4)} {i : Fin 4}
    (hi : i∉T) : 0<exitSchur X T i := by
  let w := exitVector X T i
  have he : exitSchur X T i=∑ j, w j*gramFor X w j := by
    symm
    rw [Finset.sum_eq_single i]
    · unfold exitSchur
      rw [show w i=1 from exitVector_at hX hi,one_mul]
    · intro j _ hji
      by_cases hj : j∈T
      · rw [show gramFor X w j=0 from exitVector_on hX T i hj,mul_zero]
      · rw [show w j=(Pi.single i (1:ℝ) : Four) j from exitVector_off hX T i hj,
          Pi.single_eq_of_ne hji,zero_mul]
    · simp
  rw [he,gram_energy]
  refine lt_of_le_of_ne (sqNorm5_nonneg _) ?_
  intro h
  have hfit := sqNorm5_eq_zero _ h.symm
  have hw := hX (hfit.trans (fit_zero X).symm)
  have he' : (1:ℝ)=0 := (exitVector_at hX hi).symm.trans (congrFun hw i)
  norm_num at he'

private theorem gramFor_smul (X : Predictors) (a : ℝ) (w : Four) :
    gramFor X (a•w)=a•gramFor X w := by
  simp [gramFor_eq_mulVec,Matrix.mulVec_smul]

/-- Removing one predictor changes the branch by the old coefficient times
its residualized coordinate. The hypothesis compares only the right-hand sides
of the active equations that both branches share. -/
theorem exit_coeff_difference {X : Predictors} (hX : FullRank X) {T : Finset (Fin 4)} {i : Fin 4}
    (_hi : i∉T) {u v b c : Four}
    (hb : PrincipalFor X (insert i T) u b) (hc : PrincipalFor X T v c)
    (hu : ∀ j∈T,u j=v j) : b-c=b i•exitVector X T i := by
  let d := b-c-b i•exitVector X T i
  have hd : PrincipalFor X T 0 d := by
    constructor
    · intro j hj
      dsimp [d]
      rw [gramFor_linear,gramFor_sub]
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hb.1 j (mem_insert_of_mem hj),
        hc.1 j hj,hu j hj,exitVector_on hX T i hj,sub_self,mul_zero]
    · intro j hj
      dsimp [d]
      rw [hc.2 j hj,exitVector_off hX T i hj]
      by_cases he : j=i
      · subst j
        simp
      · have hs : j∉insert i T := by simp [he,hj]
        simp [hb.2 j hs,Pi.single_eq_of_ne he]
  have h0 : PrincipalFor X T 0 0 :=
    ⟨fun j _ => congrFun (gramFor_zero X) j,fun _ _ => rfl⟩
  exact sub_eq_zero.mp (principalFor_unique hX hd h0)

theorem exit_residual_difference {X : Predictors} (hX : FullRank X) {T : Finset (Fin 4)}
    {i : Fin 4} (hi : i∉T) {u v b c : Four}
    (hb : PrincipalFor X (insert i T) u b) (hc : PrincipalFor X T v c)
    (hu : ∀ j∈T,u j=v j) :
    gramFor X b i-gramFor X c i=exitSchur X T i * b i := by
  have he := congrArg (fun w => gramFor X w i) (exit_coeff_difference hX hi hb hc hu)
  simpa [gramFor_sub,gramFor_smul,exitSchur,Pi.smul_apply,smul_eq_mul,mul_comm] using he

/-- On the reduced branch the former active correlation satisfies
`rᵢ - sᵢ λ = Schur * bᵢ`. In particular, a true sign crossing moves it
strictly towards the interior of the inactive KKT inequality. -/
theorem exit_inactive_side {X : Predictors} (hX : FullRank X) {T : Finset (Fin 4)}
    {i : Fin 4} (hi : i∉T) {t s b c : Four} {lam : ℝ}
    (hb : PrincipalFor X (insert i T) (t-lam•s) b)
    (hc : PrincipalFor X T (t-lam•s) c) :
    (t i-gramFor X c i)-s i*lam=exitSchur X T i*b i := by
  have hm := exit_residual_difference hX hi hb hc (fun _ _ => rfl)
  have hact := hb.1 i (mem_insert_self i T)
  change gramFor X b i=t i-lam*s i at hact
  linarith only [hm,hact]

#print axioms exitSchur_positive
#print axioms exit_inactive_side

end
end LastLasso
