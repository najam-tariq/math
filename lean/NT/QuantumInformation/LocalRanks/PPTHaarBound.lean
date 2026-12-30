import NT.QuantumInformation.LocalRanks.PPTNet

open Matrix Finset Set MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator NNReal ENNReal
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

variable {A D : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D] [Nonempty D]

theorem pptProbe_phaseInvariant (M : DensityMatrix A D) (v : A×D→ℂ) :
    PhaseInvariant (A×D) (pptProbe M v) := by
  intro c hc U
  unfold pptProbe fullOrbit
  rw [scalarUnitary_mul_coe,scalar_sandwich _ _ _ hc]

#print axioms pptProbe_phaseInvariant

lemma haar_abs_tail {J : Type*} [Fintype J] [DecidableEq J]
    (hconc : HaarOrbitConcentration J) (f : MatU J→ℝ) (hc : Continuous f)
    (hphase : PhaseInvariant J f)
    (hm : ∫ U,f U ∂unitaryHaar J=0)
    {L : ℝ} (hL : 0<L)
    (hf : ∀ U V, |f U-f V|≤L*hs ((U:Matrix J J ℂ)-(V:Matrix J J ℂ)))
    {t : ℝ} (ht : 0<t) :
    unitaryHaar J {U | t≤|f U|}≤
      2*ENNReal.ofReal (Real.exp (-(Fintype.card J:ℝ)*t^2/(12*L^2))) := by
  let b := ENNReal.ofReal (Real.exp (-(Fintype.card J:ℝ)*t^2/(12*L^2)))
  have h₁ : unitaryHaar J {U | t≤f U}≤b := by
    simpa only [hm,zero_add,b] using hconc f hc hphase L hL hf t ht
  have h₂ : unitaryHaar J {U | t≤ -f U}≤b := by
    have hn : (∫ U,-f U ∂unitaryHaar J)=0 := by rw [integral_neg,hm,neg_zero]
    have hd (U V : MatU J) : |-f U - -f V|≤L*hs ((U:Matrix J J ℂ)-(V:Matrix J J ℂ)) := by
      simpa only [neg_sub_neg,abs_sub_comm] using hf U V
    simpa only [hn,zero_add,b] using hconc (fun U => -f U) hc.neg (hphase.comp (fun x => -x)) L hL hd t ht
  have hs : {U | t≤|f U|} ⊆ {U | t≤f U}∪{U | t≤ -f U} := by
    intro U h
    change t≤|f U| at h
    by_cases hU : 0≤f U
    · exact Or.inl (by simpa only [abs_of_nonneg hU] using h)
    · exact Or.inr (by simpa only [abs_of_neg (lt_of_not_ge hU)] using h)
  exact (measure_mono hs).trans
    ((measure_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by rw [two_mul])))

lemma ppt_net_budget (n : ℕ) (hn : 0<n) :
    (9:ℝ)^(2*n)*(2*Real.exp (-(n:ℝ)*(1/3)^2/(12*(2/100)^2)))≤Real.exp (-(n:ℝ)) := by
  have hn₀ : 0≤(n:ℝ) := Nat.cast_nonneg _
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
  have hpow : (9:ℝ)^(2*n)≤Real.exp (16*(n:ℝ)) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<9),← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)
    nlinarith only [mul_le_mul_of_nonneg_left h hn₀]
  have hc : Real.exp (-(n:ℝ)*(1/3)^2/(12*(2/100)^2))≤Real.exp (-23*(n:ℝ)) := by
    apply Real.exp_le_exp.mpr
    norm_num
    linarith only [hn₀]
  have h2 : (2:ℝ)≤Real.exp (6*(n:ℝ)) := by
    have h := Real.add_one_le_exp (6*(n:ℝ))
    linarith only [h,hn₁]
  calc
    _ ≤ Real.exp (16*(n:ℝ))*(2*Real.exp (-23*(n:ℝ))) :=
      mul_le_mul hpow (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity) (by positivity)
    _ = 2*Real.exp (-7*(n:ℝ)) := by
      rw [mul_left_comm,← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (6*(n:ℝ))*Real.exp (-7*(n:ℝ)) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma fullOrbit_hermitian (M : DensityMatrix A D) (hM : M.IsHermitian) (U : FullU A D) :
    (fullOrbit M U).IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose _ hM

/-- The partial transpose of a small traceless orbit has norm at most
two thirds with probability at least one minus exp(-N). -/
theorem partialTranspose_orbit_norm_good (hconc : HaarOrbitConcentration (A×D))
    (w : A×D→ℝ) (hw : ∑ i,w i=0) (hband : ∀ i,|w i|≤1/100) :
    1-ENNReal.ofReal (Real.exp (-(Fintype.card (A×D):ℝ))) ≤
      unitaryHaar (A×D) {U | ‖partialTranspose
        (fullOrbit (Matrix.diagonal (fun i => (w i:ℂ))) U)‖≤2/3} := by
  let M : DensityMatrix A D := Matrix.diagonal (fun i => (w i:ℂ))
  have hM : M.IsHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext i
    simp
  have hMn : ‖M‖≤1/100 := by
    unfold M
    rw [Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1/100)]
    intro i
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hband i
  let δ : ℝ≥0 := 1/4
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨S,hS,hSc⟩ := exists_complex_input_net (I:=A×D) hδ
  let f (x : ComplexUnitSphere (A×D)) := pptProbe M (sphereCoordinates x)
  let E (x : ComplexUnitSphere (A×D)) := {U | 1/3≤|f x U|}
  let bad := ⋃ x∈S,E x
  let cutoff := Real.exp (-(Fintype.card (A×D):ℝ)*(1/3)^2/(12*(2/100)^2))
  have hE (x : ComplexUnitSphere (A×D)) : unitaryHaar (A×D) (E x)≤2*ENNReal.ofReal cutoff := by
    change unitaryHaar (A×D) {U | (1:ℝ)/3≤|pptProbe M (sphereCoordinates x) U|}≤_
    apply haar_abs_tail hconc _ (continuous_pptProbe _ _)
    · exact pptProbe_phaseInvariant _ _
    · exact pptProbe_mean_zero w hw _
    · norm_num
    · intro U V
      refine (pptProbe_lipschitz M _ (vNorm_sphereCoordinates x) U V).trans ?_
      have h1 := mul_le_mul_of_nonneg_left hMn (by norm_num : (0:ℝ)≤2)
      exact mul_le_mul_of_nonneg_right (by simpa only [div_eq_mul_inv,one_mul] using h1) (hs_nonneg _)
    · norm_num
  have hbadMeas : MeasurableSet bad := by
    apply MeasurableSet.biUnion S.countable_toSet
    intro x _
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp (continuous_pptProbe _ _).measurable)
  have hbad : unitaryHaar (A×D) bad≤ENNReal.ofReal (Real.exp (-(Fintype.card (A×D):ℝ))) := by
    calc
      _ ≤ ∑ x∈S,unitaryHaar (A×D) (E x) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _x∈S,2*ENNReal.ofReal cutoff := Finset.sum_le_sum fun x _ => hE x
      _ = ENNReal.ofReal ((S.card:ℝ)*(2*cutoff)) := by
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
        simp [ENNReal.ofReal_natCast,Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hSc' : (S.card:ℝ)≤9^(2*Fintype.card (A×D)) := by
          convert hSc using 1
          congr 1
          norm_num [δ]
        exact (mul_le_mul_of_nonneg_right hSc' (by positivity)).trans
          (ppt_net_budget _ Fintype.card_pos)
  have hsub : badᶜ ⊆ {U | ‖partialTranspose (fullOrbit M U)‖≤2/3} := by
    intro U hU
    change ‖partialTranspose (fullOrbit M U)‖≤2/3
    have hHerm : (partialTranspose (fullOrbit M U)).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [partialTranspose_adjoint,(fullOrbit_hermitian M hM U).eq]
    have ht := hermitian_opNorm_quarter_net (partialTranspose (fullOrbit M U)) hHerm S hS
      (b:=1/3) (by norm_num) (fun x hx => ?_)
    · exact ht.trans (by norm_num)
    · apply le_of_not_ge
      intro hv
      exact hU (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,hv⟩⟩)
  refine (show 1-ENNReal.ofReal (Real.exp (-(Fintype.card (A×D):ℝ)))≤
    unitaryHaar (A×D) badᶜ by
      rw [measure_compl hbadMeas (measure_ne_top _ _),measure_univ]
      exact tsub_le_tsub_left hbad 1).trans (measure_mono hsub)

#print axioms haar_abs_tail
#print axioms partialTranspose_orbit_norm_good

end
end SeparableVolume
