import Witness.LanfordWienerDivision

namespace FeigenbaumTangency

open scoped ENNReal NNReal BigOperators
open Set Filter Function
noncomputable section

def wienerLine (a b : ℝ) : WienerCoeffs := wienerConst a+wienerMonomial 1 b

theorem wienerLine_norm (a b : ℝ) : ‖wienerLine a b‖≤|a|+|b| := by
  unfold wienerLine
  simpa only [wienerMonomial_norm] using norm_add_le (wienerConst a) (wienerMonomial 1 b)

theorem wienerLine_smul (s a b : ℝ) : s • wienerLine a b=wienerLine (s*a) (s*b) := by
  simp only [wienerLine,smul_add,wienerMonomial_smul]

theorem wienerLine_sub_const (a b c : ℝ) : wienerLine a b-wienerConst c=wienerLine (a-c) b := by
  unfold wienerLine
  rw [sub_eq_add_neg,wienerMonomial_neg,add_right_comm,wienerMonomial_add_coeff]
  rfl

theorem wienerConst_sub_line (a b c : ℝ) : wienerConst a-wienerLine b c=wienerLine (a-b) (-c) := by
  change wienerMonomial 0 a-(wienerMonomial 0 b+wienerMonomial 1 c) =
    wienerMonomial 0 (a-b)+wienerMonomial 1 (-c)
  rw [sub_eq_add_neg,neg_add,wienerMonomial_neg,wienerMonomial_neg]
  change _ = wienerMonomial 0 (a+ -b)+_
  rw [←wienerMonomial_add_coeff]
  abel

theorem wienerLine_square_sub_one_bound (a b : ℝ) :
    ‖wienerMul (wienerLine a b) (wienerLine a b)-wienerConst 1‖ ≤
      |a*a-1|+|a*b|+|b*a|+|b*b| := by
  have he : wienerMul (wienerLine a b) (wienerLine a b)-wienerConst 1 =
      wienerConst (a*a-1)+wienerMonomial 1 (a*b)+wienerMonomial 1 (b*a)+wienerMonomial 2 (b*b) := by
    simp only [wienerLine,wienerConst,wienerMul_add_left,wienerMul_add_right,wienerMul_monomial,
      zero_add,add_zero,sub_eq_add_neg,wienerMonomial_neg]
    rw [←wienerMonomial_add_coeff]
    abel
  rw [he]
  calc
    _ ≤ ‖wienerConst (a*a-1)+wienerMonomial 1 (a*b)+wienerMonomial 1 (b*a)‖+
        ‖wienerMonomial 2 (b*b)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [wienerMonomial_norm]
      have h₁ := norm_add_le (wienerConst (a*a-1)+wienerMonomial 1 (a*b)) (wienerMonomial 1 (b*a))
      have h₂ := norm_add_le (wienerConst (a*a-1)) (wienerMonomial 1 (a*b))
      simp only [wienerMonomial_norm] at h₁ h₂
      linarith only [h₁,h₂]

def lanfordWienerScale (H : WienerCoeffs) : ℝ := H 0-1

def lanfordWienerInput : WienerCoeffs := wienerLine 1 (5/2)

def lanfordWienerSquareAt (H X : WienerCoeffs) : WienerCoeffs :=
  wienerConst 1-wienerMul X (wienerComp H (((2:ℝ)/5) • (X-wienerConst 1)))

def lanfordWienerX1 (H : WienerCoeffs) : WienerCoeffs :=
  (lanfordWienerScale H)^2 • lanfordWienerInput

def lanfordWienerB (H : WienerCoeffs) : WienerCoeffs :=
  lanfordWienerSquareAt H (lanfordWienerX1 H)

def lanfordWienerX2 (H : WienerCoeffs) : WienerCoeffs :=
  wienerMul (lanfordWienerB H) (lanfordWienerB H)

def lanfordWienerZ (X : WienerCoeffs) : WienerCoeffs :=
  ((2:ℝ)/5) • (X-wienerConst 1)

/-- The real coefficient envelope implied by the repaired
Lanford ball, in the unweighted H coordinates. -/
structure LanfordWienerDomain (H : WienerCoeffs) : Prop where
  constant_lower : (1399:ℝ)/1000 ≤ H 0
  constant_upper : H 0 ≤ (14:ℝ)/10
  tail_bound : (∑' n, |H (n+1)|) ≤ (532:ℝ)/1000

theorem LanfordWienerDomain.scale_interval {H : WienerCoeffs} (D : LanfordWienerDomain H) :
    (399:ℝ)/1000 ≤ lanfordWienerScale H ∧ lanfordWienerScale H ≤ 2/5 := by
  unfold lanfordWienerScale
  exact ⟨by linarith only [D.constant_lower],by linarith only [D.constant_upper]⟩

theorem LanfordWienerDomain.first_input_norm {H : WienerCoeffs} (D : LanfordWienerDomain H) :
    ‖lanfordWienerX1 H‖≤(56:ℝ)/100 := by
  have hA := wienerLine_norm 1 (5/2)
  have hS := D.scale_interval
  have hs : (lanfordWienerScale H)^2 ≤ (2/5)^2 :=
    pow_le_pow_left₀ (by linarith only [hS.1]) hS.2 _
  rw [lanfordWienerX1,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change (lanfordWienerScale H)^2*‖wienerLine 1 (5/2)‖≤_
  exact (mul_le_mul hs (by linarith only [hA,show |(1:ℝ)|+|(5:ℝ)/2| = 7/2 by norm_num] :
    ‖wienerLine 1 (5/2)‖ ≤ 7/2) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem LanfordWienerDomain.first_argument_norm {H : WienerCoeffs} (D : LanfordWienerDomain H) :
    ‖lanfordWienerZ (lanfordWienerX1 H)‖≤(1:ℝ)/2 := by
  let a := lanfordWienerScale H
  have ha := D.scale_interval
  have hsq : a^2 ≤ (2/5)^2 := pow_le_pow_left₀ (by linarith only [ha.1]) ha.2 _
  have hsq' : a^2≤1 := hsq.trans (by norm_num)
  have h : lanfordWienerZ (lanfordWienerX1 H)=wienerLine ((2/5)*(a^2-1)) (a^2) := by
    unfold lanfordWienerZ lanfordWienerX1 lanfordWienerInput
    rw [wienerLine_smul,wienerLine_sub_const,wienerLine_smul,mul_one]
    congr 1
    change (2/5)*(a^2*(5/2))=a^2
    ring
  rw [h]
  refine (wienerLine_norm _ _).trans ?_
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hsq')),
    abs_of_nonneg (sq_nonneg _)]
  linarith only [hsq]

private theorem lanfordWiener_freeze_constant (H : WienerCoeffs) :
    wienerConst 1-wienerMul (lanfordWienerX1 H) (wienerConst (H 0)) =
      wienerLine (1-H 0*(lanfordWienerScale H)^2) (-(5/2)*(H 0*(lanfordWienerScale H)^2)) := by
  unfold lanfordWienerX1 lanfordWienerInput
  rw [wienerLine_smul,mul_one]
  simp only [wienerLine,wienerMul_add_left,wienerMul_monomial,add_zero]
  rw [←wienerLine,wienerConst_sub_line]
  congr 1 <;> ring

/-- Both arguments of the power series lie strictly in the
unit coefficient ball. The second bound retains the low
coefficient cancellation in the linear approximation to B. -/
theorem LanfordWienerDomain.first_output_and_second_argument_norm {H : WienerCoeffs}
    (D : LanfordWienerDomain H) :
    ‖lanfordWienerB H‖≤(1487:ℝ)/1000 ∧ ‖lanfordWienerZ (lanfordWienerX2 H)‖≤(81:ℝ)/100 := by
  let a := lanfordWienerScale H
  let X := lanfordWienerX1 H
  let B := lanfordWienerB H
  let p := H 0*a^2
  let B₀ := wienerLine (1-p) (-(5/2)*p)
  have hp : (222:ℝ)/1000 ≤ p ∧ p ≤ (224:ℝ)/1000 := by
    have ha := D.scale_interval
    have hlo : ((399:ℝ)/1000)^2 ≤ a^2 := pow_le_pow_left₀ (by norm_num) ha.1 _
    have hhi : a^2 ≤ (2/5)^2 := pow_le_pow_left₀ (by linarith only [ha.1]) ha.2 _
    have hH : 0≤H 0 := by linarith only [D.constant_lower]
    have hl := mul_le_mul D.constant_lower hlo (by norm_num) hH
    have hh := mul_le_mul D.constant_upper hhi (sq_nonneg a) (by norm_num)
    exact ⟨by dsimp [p]; linarith only [hl],by dsimp [p]; linarith only [hh]⟩
  have h₀ : 0≤1-p := by linarith only [hp.2]
  have h₁ : -(5/2)*p≤0 := by linarith only [hp.1]
  have hB₀ : ‖B₀‖≤(1338:ℝ)/1000 := by
    have hh := wienerLine_norm (1-p) (-(5/2)*p)
    rw [abs_of_nonneg h₀,abs_of_nonpos h₁] at hh
    change ‖wienerLine (1-p) (-(5/2)*p)‖≤_
    linarith only [hh,hp.1,hp.2]
  have hDiff : ‖B-B₀‖≤(149:ℝ)/1000 := by
    have hF := lanfordWiener_freeze_constant H
    change wienerConst 1-wienerMul X (wienerConst (H 0))=B₀ at hF
    have hBC : B-B₀ = wienerMul X (wienerConst (H 0)-wienerComp H (lanfordWienerZ X)) := by
      rw [←hF,wienerMul_sub_right]
      change (_ - wienerMul X (wienerComp H (lanfordWienerZ X))) - (_ - wienerMul X (wienerConst (H 0))) = _
      abel
    have hZ := D.first_argument_norm
    have hN := wienerComp_sub_const_norm H (lanfordWienerZ X) (hZ.trans (by norm_num))
    have hTail : 0≤∑' n, |H (n+1)| := tsum_nonneg (fun n => abs_nonneg (H (n+1)))
    have hl : ‖wienerConst (H 0)-wienerComp H (lanfordWienerZ X)‖≤(266:ℝ)/1000 := by
      rw [norm_sub_rev]
      exact hN.trans ((mul_le_mul hZ D.tail_bound hTail (by norm_num)).trans (by norm_num))
    rw [hBC]
    exact (wienerMul_norm_le _ _).trans
      ((mul_le_mul D.first_input_norm hl (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hB : ‖B‖≤(1487:ℝ)/1000 := by
    have hh := norm_add_le (B-B₀) B₀
    rw [sub_add_cancel] at hh
    linarith only [hh,hDiff,hB₀]
  have hB₀SQ : ‖wienerMul B₀ B₀-wienerConst 1‖≤(1583:ℝ)/1000 := by
    have hh := wienerLine_square_sub_one_bound (1-p) (-(5/2)*p)
    have ha₀ : (776:ℝ)/1000 ≤ 1-p := by linarith only [hp.2]
    have ha₁ : 1-p ≤ (778:ℝ)/1000 := by linarith only [hp.1]
    have hb₀ : 0 ≤ (5/2)*p := by linarith only [hp.1]
    have hb₁ : (5/2)*p ≤ (560:ℝ)/1000 := by linarith only [hp.2]
    rw [abs_of_nonpos (by nlinarith only [mul_nonneg h₀ (show 0≤p by linarith only [hp.1]),hp.1] :
        (1-p)*(1-p)-1≤0),
      abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h₀ h₁),
      abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h₁ h₀),
      abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos h₁ h₁)] at hh
    have e₀ := mul_le_mul ha₀ ha₀ (by norm_num : (0:ℝ) ≤ 776/1000) h₀
    have e₁ := mul_le_mul ha₁ hb₁ hb₀ (by norm_num : (0:ℝ) ≤ 778/1000)
    have e₂ := mul_le_mul hb₁ hb₁ hb₀ (by norm_num : (0:ℝ) ≤ 560/1000)
    exact hh.trans (by nlinarith only [e₀,e₁,e₂])
  have hMulDiff : ‖wienerMul B B-wienerMul B₀ B₀‖≤(421:ℝ)/1000 := by
    have he : wienerMul B B-wienerMul B₀ B₀ =
        wienerMul (B-B₀) B+wienerMul B₀ (B-B₀) := by
      rw [wienerMul_sub_left,wienerMul_sub_right]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have ha₁ := (wienerMul_norm_le (B-B₀) B).trans
      (mul_le_mul hDiff hB (norm_nonneg _) (by norm_num))
    have ha₂ := (wienerMul_norm_le B₀ (B-B₀)).trans
      (mul_le_mul hB₀ hDiff (norm_nonneg _) (by norm_num))
    linarith only [ha₁,ha₂]
  have he : wienerMul B B-wienerConst 1 =
      (wienerMul B B-wienerMul B₀ B₀)+(wienerMul B₀ B₀-wienerConst 1) := by abel
  refine ⟨hB,?_⟩
  change ‖((2:ℝ)/5) • (wienerMul B B-wienerConst 1)‖≤_
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  have hh := norm_add_le (wienerMul B B-wienerMul B₀ B₀) (wienerMul B₀ B₀-wienerConst 1)
  linarith only [hh,hMulDiff,hB₀SQ]

theorem LanfordWienerDomain.first_output_norm {H : WienerCoeffs} (D : LanfordWienerDomain H) :
    ‖lanfordWienerB H‖≤(1487:ℝ)/1000 :=
  D.first_output_and_second_argument_norm.1

theorem LanfordWienerDomain.second_argument_norm {H : WienerCoeffs} (D : LanfordWienerDomain H) :
    ‖lanfordWienerZ (lanfordWienerX2 H)‖≤(81:ℝ)/100 :=
  D.first_output_and_second_argument_norm.2

#print axioms LanfordWienerDomain.first_argument_norm
#print axioms LanfordWienerDomain.second_argument_norm
#print axioms LanfordWienerDomain.first_output_norm

end
end FeigenbaumTangency
