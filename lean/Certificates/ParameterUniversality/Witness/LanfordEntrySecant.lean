import Witness.LanfordCompletedTimeCurve

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- Vanishing first time jet at the origin gives a separation bound
of the quadratic scale for the entire initial rescaled curve. -/
theorem scaled_entry_separation_of_zero_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : ℝ → E) (hZ : ContDiff ℝ 2 Z) (hZero : deriv Z 0=0) :
    ∃ C≥0, ∀ q∈Icc (0:ℝ) 1, ∀ u∈Icc (-1:ℝ) 1, ∀ v∈Icc (-1:ℝ) 1,
      ‖Z (v*q)-Z (u*q)‖ ≤ C*q^2*|v-u| := by
  let I := Icc (-1:ℝ) 1
  have hZ' : ContDiff ℝ 1 (deriv Z) :=
    ((contDiff_succ_iff_deriv (n:=1)).mp (by simpa using hZ)).2.2
  have hZ'' : Continuous (deriv (deriv Z)) :=
    contDiff_zero.mp (((contDiff_succ_iff_deriv (n:=0)).mp (by simpa using hZ')).2.2)
  have hDf : Differentiable ℝ Z := hZ.differentiable (by norm_num)
  have hD' : Differentiable ℝ (deriv Z) := hZ'.differentiable (by norm_num)
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact I).exists_bound_of_continuousOn hZ''.continuousOn
  have hMem : (0:ℝ)∈I := by norm_num [I]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 hMem)
  refine ⟨C,hC0,?_⟩
  intro q hq u hu v hv
  have hD (x : ℝ) (hx : x∈I) : ‖deriv Z x‖ ≤ C*|x| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hD' t) hC (convex_Icc (-1:ℝ) 1) hMem hx
    rwa [hZero,sub_zero,sub_zero,Real.norm_eq_abs] at h
  let f := fun x : ℝ => Z (x*q)
  have hF (x : ℝ) : HasDerivAt f (q • deriv Z (x*q)) x := by
    have h := (hDf (x*q)).hasDerivAt.scomp x ((hasDerivAt_id x).mul_const q)
    simpa only [f,Function.comp_def,id_eq,one_mul] using h
  have hBound (x : ℝ) (hx : x∈I) : ‖deriv f x‖ ≤ C*q^2 := by
    have hQ : |x*q| ≤ q := by
      rw [abs_mul,abs_of_nonneg hq.1]
      exact mul_le_of_le_one_left hq.1 (abs_le.mpr hx)
    have h := hD (x*q) (abs_le.mp (hQ.trans hq.2))
    rw [(hF x).deriv,norm_smul,Real.norm_eq_abs,abs_of_nonneg hq.1]
    exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hQ hC0)) hq.1).trans_eq
      (by ring)
  have hf := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hF x).differentiableAt) hBound (convex_Icc (-1:ℝ) 1) hu hv
  simpa only [f,Real.norm_eq_abs] using hf

/-- The actual normalized input curve has a separation bound of the
right scale for the paired propagation estimate. -/
theorem LanfordBranchSetup.actual_scaled_input_separation
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U v b : ℝ → ℝ} {a q : ℝ} {Φ : ℝ → ℝ → ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (D : AnalyticQuadraticConjugateData F v b Φ)
    (m : ℕ) {lam : ℝ} (hLam : 1 ≤ lam) :
    let G := oddQuadraticConjugate F v Φ
    ∃ (Z : ℝ → CompletedOldRealJets m) (C : ℝ), 0 ≤ C ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ∃ f : oldSmoothEvenDirections, Z t=oldRealJetDense m f ∧
        EqOn f.val (fun x => normalizeCriticalValue (G t) x-F x) (Icc (-1) 1)) ∧
      ∀ (n : ℕ) (u : ℝ), u∈Icc (-1:ℝ) 1 → ∀ v∈Icc (-1:ℝ) 1,
        let q := ((Real.sqrt lam)⁻¹)^n
        ‖(Z (v*q):OldRealFullJets m)-(Z (u*q):OldRealFullJets m)‖ ≤ C*q^2*|v-u| := by
  obtain ⟨Z,h,M,hS,h0,hZ,_,_,he,_,_⟩ := B.signed_family_completed_time_curve D m
  obtain ⟨C,hC,hBound⟩ := scaled_entry_separation_of_zero_deriv (fun x => (Z x:OldRealFullJets m))
    (hS.of_le (WithTop.coe_le_coe.mpr le_top)) hZ
  have hSqrt : 1 ≤ Real.sqrt lam := by rw [←Real.sqrt_one]; exact Real.sqrt_le_sqrt hLam
  refine ⟨Z,C,hC,he,?_⟩
  intro n u hu v hv
  let q := ((Real.sqrt lam)⁻¹)^n
  have hq : q∈Icc (0:ℝ) 1 := ⟨pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _,
    pow_le_one₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_le_one_of_one_le₀ hSqrt)⟩
  exact hBound q hq u hu v hv

#print axioms scaled_entry_separation_of_zero_deriv
#print axioms LanfordBranchSetup.actual_scaled_input_separation

end
end FeigenbaumTangency
