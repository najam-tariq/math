import Witness.LanfordCompletedTimeCurve

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- In the rescaled initial time curve the second derivative has no
growing multiplier: the time scale cancels it exactly. -/
theorem rescaled_seed_quadratic_secant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : ℝ → E) (hZ : ContDiff ℝ 2 Z) {lam : ℝ} (hLam : 1≤lam) :
    ∃ M≥0, ∀ (n : ℕ) (x : ℝ), x∈Icc (-1:ℝ) 1 → ∃ d : E,
      ∀ y∈Icc (-1:ℝ) 1,
        let P := fun a : ℝ => lam^n • Z (a*((Real.sqrt lam)⁻¹)^n)
        ‖P y-P x-(y-x) • d‖≤M*(y-x)^2 := by
  let I := Icc (-1:ℝ) 1
  have hZ' : ContDiff ℝ 1 (deriv Z) :=
    ((contDiff_succ_iff_deriv (n:=1)).mp (by simpa using hZ)).2.2
  have hZ'' : Continuous (deriv (deriv Z)) :=
    contDiff_zero.mp (((contDiff_succ_iff_deriv (n:=0)).mp (by simpa using hZ')).2.2)
  have hD : Differentiable ℝ Z := hZ.differentiable (by norm_num)
  have hD' : Differentiable ℝ (deriv Z) := hZ'.differentiable (by norm_num)
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact I).exists_bound_of_continuousOn hZ''.continuousOn
  have hC0 : 0≤C := (norm_nonneg _).trans (hC 0 (by norm_num [I]))
  refine ⟨C,hC0,?_⟩
  intro n x hx
  let q := ((Real.sqrt lam)⁻¹)^n
  let P := fun a : ℝ => lam^n • Z (a*q)
  let U := fun a : ℝ => (lam^n*q) • deriv Z (a*q)
  have hlam : 0<lam := zero_lt_one.trans_le hLam
  have hSq : 1≤Real.sqrt lam := by
    rw [←Real.sqrt_one]
    exact Real.sqrt_le_sqrt hLam
  have hq0 : 0<q := pow_pos (inv_pos.mpr (Real.sqrt_pos.2 hlam)) _
  have hq1 : q≤1 := pow_le_one₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_le_one_of_one_le₀ hSq)
  have hScale : lam^n*q*q=1 := by
    dsimp only [q]
    rw [mul_assoc,←pow_two,pow_right_comm (√lam)⁻¹ n 2,inv_pow,Real.sq_sqrt hlam.le,
      ←mul_pow,mul_inv_cancel₀ hlam.ne',one_pow]
  have hP (a : ℝ) : HasDerivAt P (U a) a := by
    have h := ((hD (a*q)).hasDerivAt.scomp a ((hasDerivAt_id a).mul_const q)).const_smul (lam^n)
    simpa only [P,U,Function.comp_def,id_eq,one_mul,smul_smul] using h
  have hU (a : ℝ) : HasDerivAt U (deriv (deriv Z) (a*q)) a := by
    have h := ((hD' (a*q)).hasDerivAt.scomp a ((hasDerivAt_id a).mul_const q)).const_smul (lam^n*q)
    simpa only [U,Function.comp_def,id_eq,one_mul,smul_smul,hScale,one_smul] using h
  have hBound (a : ℝ) (ha : a∈I) : ‖deriv (deriv Z) (a*q)‖≤C := by
    apply hC
    apply abs_le.mp
    rw [abs_mul,abs_of_pos hq0]
    exact (mul_le_of_le_one_right (abs_nonneg a) hq1).trans (abs_le.mpr ha)
  refine ⟨U x,?_⟩
  intro y hy
  let J := uIcc x y
  have hJ : J⊆I := uIcc_subset_Icc hx hy
  have hDiff (s : ℝ) (hs : s∈J) : ‖U s-U x‖≤C*|y-x| := by
    have h' := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun a _ => (hU a).differentiableAt) (fun a ha => by rw [(hU a).deriv]; exact hBound a ha)
      (convex_Icc (-1:ℝ) 1) hx (hJ hs)
    rw [Real.norm_eq_abs] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hs) hC0)
  let Q := fun a : ℝ => P a-a • U x
  have hDq (s : ℝ) : HasDerivAt Q (U s-U x) s := by
    have h := (hP s).sub ((hasDerivAt_id s).smul_const (U x))
    simpa only [Q,one_smul] using h
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hDq s).differentiableAt)
    (fun s hs => by rw [(hDq s).deriv]; exact hDiff s hs)
    (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  have he : Q y-Q x=P y-P x-(y-x) • U x := by
    dsimp only [Q]
    rw [sub_smul]
    abel
  rw [he,Real.norm_eq_abs,mul_assoc,←pow_two,sq_abs] at hh
  exact hh

/-- The smooth completed time curve of the actual signed family has
the uniform remainder at entry, before any nonlinear returns. -/
theorem LanfordBranchSetup.actual_rescaled_seed_remainder
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (D : AnalyticQuadraticConjugateData F v b Φ)
    (m : ℕ) {lam : ℝ} (hLam : 1≤lam) :
    let G := oddQuadraticConjugate F v Φ
    ∃ (Z : ℝ → CompletedOldRealJets m) (C : ℝ), 0≤C ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ∃ f : oldSmoothEvenDirections, Z t=oldRealJetDense m f ∧
        EqOn f.val (fun x => normalizeCriticalValue (G t) x-F x) (Icc (-1) 1)) ∧
      ∀ (n : ℕ) (x : ℝ), x∈Icc (-1:ℝ) 1 → ∃ d : OldRealFullJets m,
        ∀ y∈Icc (-1:ℝ) 1,
          let P := fun a : ℝ => lam^n • (Z (a*((Real.sqrt lam)⁻¹)^n):OldRealFullJets m)
          ‖P y-P x-(y-x) • d‖≤C*(y-x)^2 := by
  obtain ⟨Z,_,_,hSmooth,_,_,_,_,hEq,_,_⟩ := B.signed_family_completed_time_curve D m
  obtain ⟨C,hC,hRem⟩ := rescaled_seed_quadratic_secant (fun t => (Z t:OldRealFullJets m))
    (hSmooth.of_le (WithTop.coe_le_coe.mpr le_top)) hLam
  exact ⟨Z,C,hC,hEq,hRem⟩

#print axioms rescaled_seed_quadratic_secant
#print axioms LanfordBranchSetup.actual_rescaled_seed_remainder

end
end FeigenbaumTangency
