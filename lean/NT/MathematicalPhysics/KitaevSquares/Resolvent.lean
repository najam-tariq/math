import NT.MathematicalPhysics.KitaevSquares.Diagonal

namespace LocalSquares

open scoped ENNReal InnerProductSpace

noncomputable section

def normMultiplier (f : Config→ℂ) (K : ℝ) (hK : 0≤K)
    (hf : ∀ i, ‖f i‖≤K) (u : GNS) : GNS := by
  refine ⟨fun i=>f i*u i, (memℓp_gen_iff (p:=2) (by norm_num)).mpr ?_⟩
  simp only [show (2:ℝ≥0∞).toReal=2 by norm_num,Real.rpow_two]
  apply Summable.of_nonneg_of_le (fun i=>sq_nonneg _)
    (fun i=>?_ ) ((norm_sq_summable u).mul_left (K^2))
  rw [norm_mul,mul_pow]
  gcongr
  exact hf i

@[simp] theorem multiplier_at (f : Config→ℂ) (K : ℝ) (hK : 0≤K)
    (hf : ∀ i, ‖f i‖≤K) (u : GNS) (F : Config) :
    normMultiplier f K hK hf u F=f F*u F := rfl

theorem multiplier_norm (f : Config→ℂ) (K : ℝ) (hK : 0≤K)
    (hf : ∀ i, ‖f i‖≤K) (u : GNS) :
    ‖normMultiplier f K hK hf u‖≤K*‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
  rw [norm_sq_tsum,mul_pow,norm_sq_tsum,←tsum_mul_left]
  apply (norm_sq_summable _).tsum_le_tsum _ ((norm_sq_summable _).mul_left (K^2))
  intro i
  rw [multiplier_at,norm_mul,mul_pow]
  gcongr
  exact hf i

def diagonalOp (f : Config→ℂ) (K : ℝ) (hK : 0≤K) (hf : ∀ i, ‖f i‖≤K) : Op :=
  (show GNS →ₗ[ℂ] GNS from
    { toFun := normMultiplier f K hK hf
      map_add' := fun a b => lp.ext (funext (fun i=>by
        change f i*(a i+b i)=f i*a i+f i*b i
        ring))
      map_smul' := fun r a => lp.ext (funext (fun i=>by
        change f i*(r*a i)=r*(f i*a i)
        ring)) }).mkContinuous K (multiplier_norm f K hK hf)

@[simp] theorem diagonalOp_apply (f : Config→ℂ) (K : ℝ) (hK : 0≤K) (hf : ∀ i, ‖f i‖≤K)
    (u : GNS) (i : Config) : diagonalOp f K hK hf u i=f i*u i := rfl

def resolventGraph (z : ℝ) (u v : GNS) : Prop :=
  ∀ F : Config, v F=((energy F-z:ℝ):ℂ)*u F

/-- The graph of H − z has a bounded two-sided inverse for every real
z in the open interval between the vacuum and the excitation at one. -/
theorem gap_resolvent {z : ℝ} (hz : 0<z) (h₁ : z<1) :
    ∃ B : Op, (∀ v, resolventGraph z (B v) v) ∧
      ∀ u v, resolventGraph z u v → B v=u := by
  let a := min z (1-z)
  have ha : 0<a := lt_min hz (sub_pos.mpr h₁)
  have hE (F : Config) : a≤|energy F-z| := by
    by_cases hF : F=∅
    · subst F
      rw [energy_vacuum,zero_sub,abs_neg,abs_of_pos hz]
      exact min_le_left z (1-z)
    · have hp := energy_gap hF
      rw [abs_of_nonneg (by linarith)]
      exact (min_le_right z (1-z)).trans (by linarith)
  have hNE (F : Config) : (↑(energy F-z):ℂ)≠0 := by
    exact_mod_cast (show energy F-z≠0 from abs_pos.mp (ha.trans_le (hE F)))
  let d (F : Config) : ℂ := (↑(energy F-z):ℂ)⁻¹
  have hb (F : Config) : ‖d F‖≤1/a := by
    dsimp [d]
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,←one_div]
    exact one_div_le_one_div_of_le ha (hE F)
  let B := diagonalOp d (1/a) (by positivity) hb
  refine ⟨B,?_,?_⟩
  · intro v F
    change v F=(↑(energy F-z):ℂ)* (d F*v F)
    rw [show d F=(↑(energy F-z):ℂ)⁻¹ from rfl,←mul_assoc,mul_inv_cancel₀ (hNE F),one_mul]
  · intro u v h
    apply lp.ext
    funext F
    change d F*v F=u F
    rw [h F,show d F=(↑(energy F-z):ℂ)⁻¹ from rfl,←mul_assoc,inv_mul_cancel₀ (hNE F),one_mul]

#print axioms gap_resolvent
end
end LocalSquares
