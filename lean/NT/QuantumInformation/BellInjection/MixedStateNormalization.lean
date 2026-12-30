import NT.QuantumInformation.BellInjection.PhysicalCutOperator

open Finset Matrix
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d]
variable {R : Type*} [Fintype R] [DecidableEq R]

lemma bellSpectral_adjoint (w : BellLabel d→ℂ) :
    (bellSpectral d w)ᴴ=bellSpectral d (fun u => star (w u)) := by
  unfold bellSpectral
  rw [Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul,bellProjector_isHermitian]

lemma bellSpectral_mul_spectral (w z : BellLabel d→ℂ) :
    bellSpectral d w*bellSpectral d z=bellSpectral d (fun u => w u*z u) := by
  unfold bellSpectral
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_mul]
  have h (u : BellLabel d) : (w u • bellProjector d u)*(z v • bellProjector d v)=
      if u=v then (w v*z v) • bellProjector d v else 0 := by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,bellProjector_mul]
    by_cases hu : u=v <;> simp [hu]
  simp only [h,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem bellEvolution_unitary (θ : ℝ) :
    (bellEvolution d θ)ᴴ*bellEvolution d θ=1 := by
  unfold bellEvolution
  rw [bellSpectral_adjoint,bellSpectral_mul_spectral]
  have he (u : BellLabel d) : star (energyPhase d θ u)*energyPhase d θ u=1 := by
    rw [mul_comm,energyPhase_gap,sub_self,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  simp only [bellSpectral,he,one_smul,bellProjector_sum]

lemma bellEvolution_opNorm_le (θ : ℝ) : ‖bellEvolution d θ‖≤1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (bellEvolution d θ)
  rw [bellEvolution_unitary,norm_one] at h
  by_contra! hh
  have hlt := mul_lt_mul_of_pos_right hh (zero_lt_one.trans hh)
  rw [one_mul,← h] at hlt
  exact hh.not_gt hlt

lemma extendHub_adjoint (P : Matrix (Hubs d) (Hubs d) ℂ) :
    (extendHub d P : Matrix (RefHubs R d) (RefHubs R d) ℂ)ᴴ=extendHub d Pᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply,extendHub_apply,extendHub_apply]
  by_cases h : x.1=y.1
  · rw [if_pos h.symm,if_pos h]
    rfl
  · rw [if_neg (Ne.symm h),if_neg h,star_zero]

/-- The prepared input is an equally weighted mixture of normalized
rank-one states, one for each initial hub basis label. A contraction
on the whole space preserves the unit dual trace bound. -/
theorem preparedReference_conjugation_bound (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1)
    (W : Matrix (RefHubs R d) (RefHubs R d) ℂ) (hW : ‖W‖≤1) :
    TraceBound (W*preparedReference d ψ*Wᴴ) 1 := by
  rw [preparedReference_outer,Finset.mul_sum,Finset.sum_mul]
  let K (c : Site d) := (d:ℂ)⁻¹ • outer (W *ᵥ liftInput d ψ c) (W *ᵥ liftInput d ψ c)
  have he (c : Site d) :
      W*((d:ℂ)⁻¹ • outer (liftInput d ψ c) (liftInput d ψ c))*Wᴴ=K c := by
    unfold K
    rw [mul_smul_comm,smul_mul_assoc,mul_outer,outer_mul_conjTranspose]
  simp only [he]
  have hb (c : Site d) : TraceBound (K c) (1/(d:ℝ)) := by
    let a := W *ᵥ liftInput d ψ c
    have ha : euclideanSize a≤1 := by
      refine (euclideanSize_mulVec W _).trans ?_
      rw [liftInput_size]
      simpa only [one_mul] using mul_le_mul hW hψ (euclideanSize_nonneg _) (by norm_num)
    have hA := (traceBound_outer a a).smul ((d:ℂ)⁻¹)
    refine hA.mono ?_
    rw [norm_inv,Complex.norm_natCast,one_div]
    exact (mul_le_mul_of_nonneg_left (by
      simpa only [one_mul] using mul_le_mul ha ha (euclideanSize_nonneg _) (by norm_num))
        (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (mul_one _)
  have hh := TraceBound.sum Finset.univ K (fun _ => 1/(d:ℝ)) (fun c _ => hb c)
  have hd : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rwa [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,one_div,mul_inv_cancel₀ hd] at hh

variable {J : Type*} [Fintype J]

lemma averagedReferenceBlock_unitary_sum (m : ℕ) (g t visible : ℝ) (ψ : R×Site d→ℂ) :
    averagedReferenceBlock d (J := J) m g t visible ψ =
      ∑ σ : BathBasis J m, uniformBathMass J m •
        ((extendHub d (bellEvolution d (g*t*(visible+bathField σ))))*preparedReference d ψ*
          (extendHub d (bellEvolution d (g*t*(visible+bathField σ))))ᴴ) := by
  ext x y
  unfold averagedReferenceBlock hiddenAveragedEvolution
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,uniformBathMass,extendHub_adjoint,
    extendHub_sandwich_entry]
  rfl

theorem averagedReferenceBlock_traceBound (m : ℕ) [NeZero m] (g t visible : ℝ)
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1) :
    TraceBound (averagedReferenceBlock d (J := J) m g t visible ψ) 1 := by
  rw [averagedReferenceBlock_unitary_sum]
  let W (σ : BathBasis J m) : Matrix (RefHubs R d) (RefHubs R d) ℂ :=
    extendHub d (bellEvolution d (g*t*(visible+bathField σ)))
  let C := ‖uniformBathMass J m‖
  have hW (σ : BathBasis J m) : ‖W σ‖≤1 :=
    (extendHub_opNorm_le d _).trans (bellEvolution_opNorm_le _ _)
  have hterm (σ : BathBasis J m) :
      TraceBound (uniformBathMass J m • (W σ*preparedReference d ψ*(W σ)ᴴ)) C := by
    have h := (preparedReference_conjugation_bound d ψ hψ (W σ) (hW σ)).smul (uniformBathMass J m)
    simpa only [mul_one,C] using h
  have h := TraceBound.sum Finset.univ (fun σ : BathBasis J m =>
    uniformBathMass J m • (W σ*preparedReference d ψ*(W σ)ᴴ)) (fun _ => C) (fun σ _ => hterm σ)
  have hm : (2*m:ℝ)≠0 := by simpa using (show (m:ℝ)≠0 from Nat.cast_ne_zero.mpr (NeZero.ne m))
  have he : ((Fintype.card (BathBasis J m):ℕ):ℝ)*C=1 := by
    unfold C uniformBathMass
    rw [norm_inv,norm_pow,Complex.norm_natCast,Fintype.card_fun,bathSite_card,Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ (by simpa using hm))
  rwa [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,he] at h

lemma purity_bound_from_traceBound {X : Type*} [Fintype X] [DecidableEq X]
    (M : Matrix X X ℂ) (hM : TraceBound M 1) : ‖squareTrace M‖≤‖M‖ := by
  by_cases h : ‖M‖=0
  · simp [norm_eq_zero.mp h,squareTrace]
  · let c := ‖M‖
    have hc : 0<c := (norm_nonneg _).lt_of_ne (Ne.symm h)
    let W : Matrix X X ℂ := (c:ℂ)⁻¹ • M
    have hW : ‖W‖≤1 := by
      unfold W
      rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
      exact le_of_eq (inv_mul_cancel₀ hc.ne')
    have hh := hM W hW
    change ‖((c:ℂ)⁻¹ • M)*M |> Matrix.trace‖≤1 at hh
    rw [smul_mul_assoc,Matrix.trace_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hc] at hh
    exact (inv_mul_le_one₀ hc).mp hh

#print axioms bellEvolution_unitary
#print axioms preparedReference_conjugation_bound
#print axioms averagedReferenceBlock_traceBound
#print axioms purity_bound_from_traceBound

end
end FastScramblers
