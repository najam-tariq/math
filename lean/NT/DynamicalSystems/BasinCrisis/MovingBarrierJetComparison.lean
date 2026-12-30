import NT.DynamicalSystems.BasinCrisis.MovingBarrierQuotient
import NT.DynamicalSystems.BasinCrisis.TwoSidedChartComparison
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace BasinCrisis

open Set Function
open scoped Topology
noncomputable section

/-- The actual graph displacement in the real three-coordinate lift. -/
def movingBarrierDisplacement (l : ℝ→ℝ) (p : LiftState) : LiftState :=
  (0,0,movingBarrierGraph l (p.1,p.2.1))

private theorem oneDim_jet2_bound {f : ℝ→ℝ} {a : ℝ}
    (h0 : ∀ x, ‖f x‖≤a) (h1 : ∀ x, ‖deriv f x‖≤a)
    (h2 : ∀ x, ‖deriv (deriv f) x‖≤a) :
    UniformChartJets f 2 a := by
  intro x j hj
  have e : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases e with e|e|e
  · subst j
    simpa only [norm_iteratedFDeriv_zero] using h0 x
  · subst j
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_one] using h1 x
  · subst j
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,show (2:ℕ)=1+1 from rfl,
      iteratedDeriv_succ,iteratedDeriv_one]
    exact h2 x

theorem movingBarrierProfile_jet2 : UniformChartJets movingBarrierProfile 2 (2*Real.pi) := by
  have hA : 1≤2*Real.pi := by linarith [Real.pi_gt_three]
  apply oneDim_jet2_bound
  · exact fun x => (movingBarrierProfile_abs_global x).trans hA
  · intro x
    rw [(movingBarrierProfile_hasDerivAt x).deriv,Real.norm_eq_abs]
    exact (Real.abs_cos_le_one _).trans hA
  · intro x
    have h : deriv movingBarrierProfile=fun z => Real.cos ((2*Real.pi)*z) :=
      funext fun z => (movingBarrierProfile_hasDerivAt z).deriv
    rw [h,(movingBarrierProfile_second_hasDerivAt x).deriv,Real.norm_eq_abs,abs_mul,
      abs_neg,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private theorem chart_jets_precomp_contraction
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : E→L[ℝ] F) (hP : ‖P‖≤1) {f : F→G} {j₀ : ℕ}
    (hf : ContDiff ℝ j₀ f) {a : ℝ} (h : UniformChartJets f j₀ a) :
    UniformChartJets (f ∘ P) j₀ a := by
  intro x j hj
  rw [P.iteratedFDeriv_comp_right hf x (show (j:WithTop ℕ∞) ≤ j₀ by exact_mod_cast hj)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hP)).trans (h _ j hj)

theorem movingBarrierDisplacement_jet2 {l : ℝ→ℝ} (hl : ContDiff ℝ 2 l) {e : ℝ} (he : 0≤e)
    (h0 : ∀ x, ‖l x‖≤e) (h1 : ∀ x, ‖deriv l x‖≤e) (h2 : ∀ x, ‖deriv (deriv l) x‖≤e) :
    ContDiff ℝ 2 (movingBarrierDisplacement l) ∧
      UniformChartJets (movingBarrierDisplacement l) 2 (8*Real.pi*e) := by
  let X := ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)
  let T := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ))
  let I := (ContinuousLinearMap.inr ℝ ℝ (ℝ×ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have hX : ‖X‖≤1 := ContinuousLinearMap.norm_fst_le _ _ _
  have hT : ‖T‖≤1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (ContinuousLinearMap.norm_fst_le _ _ _) (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le _ _ _))
  have hI : ‖I‖≤1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (ContinuousLinearMap.norm_inr_le_one _ _ _) (norm_nonneg _)
      (ContinuousLinearMap.norm_inr_le_one _ _ _))
  let f := movingBarrierProfile ∘ X
  let g := l ∘ T
  let b (p : LiftState) := f p*g p
  have hf : ContDiff ℝ 2 f := (movingBarrierProfile_contDiff 2).comp X.contDiff
  have hg : ContDiff ℝ 2 g := hl.comp T.contDiff
  have hb : ContDiff ℝ 2 b := hf.mul hg
  have hfb : UniformChartJets f 2 (2*Real.pi) := chart_jets_precomp_contraction X hX (movingBarrierProfile_contDiff (2:ℕ))
    movingBarrierProfile_jet2
  have hgb : UniformChartJets g 2 e := chart_jets_precomp_contraction T hT hl (oneDim_jet2_bound h0 h1 h2)
  change ContDiff ℝ 2 (I ∘ b) ∧ UniformChartJets (I ∘ b) 2 (8*Real.pi*e)
  refine ⟨I.contDiff.comp hb,?_⟩
  intro p j hj
  have ht : (j:WithTop ℕ∞)≤2 := by exact_mod_cast hj
  refine (I.norm_iteratedFDeriv_comp_left (hb.contDiffAt (x:=p)) ht).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) hI).trans ?_
  refine (norm_iteratedFDeriv_mul_le hf hg p ht).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)*(2*Real.pi)*e := by
      apply Finset.sum_le_sum
      intro i hi
      have hji : i≤j := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hfb p i (hji.trans hj)) (Nat.cast_nonneg _))
        (hgb p (j-i) ((Nat.sub_le j i).trans hj)) (norm_nonneg _) (by positivity)
    _ = (2:ℝ)^j * (2*Real.pi) * e := by
      rw [←Finset.sum_mul,←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ 8*Real.pi*e := by
      have hh : (2:ℝ)^j≤4 := (pow_le_pow_right₀ (by norm_num) hj).trans_eq (by norm_num)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) he).trans_eq (by ring)

/-- After straightening the exact moving barrier, the full map
and its first two derivatives remain close to the fixed reference
on the ordinary upper band. -/
theorem shifted_moving_upper_lift_jet_near
    {L ref : LiftState→LiftState} (hL : ContDiff ℝ 2 L) (hR : ContDiff ℝ 3 ref)
    {B σ w : ℝ} (hB : 1≤B) (hRb : UniformChartPositiveJets ref 3 B)
    (hσ : 0≤σ) (hw : 0≤w) (hw₁ : w≤1)
    {l : ℝ→ℝ} (hl : ContDiff ℝ 2 l)
    (hA : UniformChartJets (movingBarrierDisplacement l) 2 w)
    (hE : ∀ p : LiftState, p.2.2∈Icc (-1) (highTop+1) →
      ∀ j : ℕ, j≤2 → ‖iteratedFDeriv ℝ j (L-ref) p‖≤σ) :
    UniformLiftJetNear (barrierShift (movingBarrierGraph l) ∘ L ∘ barrierUnshift (movingBarrierGraph l))
      ref 0 highTop (5*B*w+8*σ+2*w*(8*(B+σ))^2) := by
  let a := movingBarrierDisplacement l
  let L' := barrierShift (movingBarrierGraph l) ∘ L ∘ barrierUnshift (movingBarrierGraph l)
  have ha : ContDiff ℝ 2 a := by
    unfold a movingBarrierDisplacement
    exact contDiff_const.prodMk (contDiff_const.prodMk
      ((movingBarrierGraph_contDiff hl).comp (contDiff_fst.prodMk contDiff_snd.fst)))
  have hL' : ContDiff ℝ 2 L' :=
    (barrierShift_contDiff (movingBarrierGraph_contDiff hl)).comp
      (hL.comp (barrierUnshift_contDiff (movingBarrierGraph_contDiff hl)))
  have hR₂ : ContDiff ℝ 2 ref := hR.of_le (by norm_num)
  have hAr : barrierUnshift (movingBarrierGraph l) = id+a := by
    ext p <;> simp [barrierUnshift,a,movingBarrierDisplacement]
  have hBr : barrierShift (movingBarrierGraph l) = id+(-a) := by
    ext p <;> simp [barrierShift,a,movingBarrierDisplacement,sub_eq_add_neg]
  have hNear (p : LiftState) (hp : p.2.2∈Icc 0 highTop) (j : ℕ) (hj : j≤2) :
      ‖iteratedFDeriv ℝ j (L'-ref) p‖≤5*B*w+8*σ+2*w*(8*(B+σ))^2 := by
    have hA0 := hA p 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at hA0
    have hZ : |(a p).2.2|≤1 := by
      apply le_trans _ (hA0.trans hw₁)
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hT : (p+a p).2.2∈Icc (-1) (highTop+1) :=
      ⟨by simpa only [Prod.snd_add,zero_add] using add_le_add hp.1 (abs_le.mp hZ).1,
       by simpa only [Prod.snd_add] using add_le_add hp.2 (abs_le.mp hZ).2⟩
    have hC : ∀ q j, j≤2 → ‖iteratedFDeriv ℝ j (-a) q‖≤w := by
      intro q j hj
      rw [iteratedFDeriv_neg,Pi.neg_apply,norm_neg]
      exact hA q j hj
    unfold L'
    rw [hAr,hBr]
    exact two_sided_chart_jet_error_at hB hw hw₁ hσ hw p hL hR ha ha.neg hRb
      (hA p) (hE _ hT) (hC _) j hj
  constructor
  · intro p hp
    simpa only [norm_iteratedFDeriv_zero,Pi.sub_apply] using hNear p hp 0 (by decide)
  · intro p hp
    have h := hNear p hp 1 (by decide)
    rw [norm_iteratedFDeriv_one,fderiv_sub (hL'.differentiable (by norm_num) p)
      (hR₂.differentiable (by norm_num) p)] at h
    exact h
  · intro p hp
    have h := hNear p hp 2 (by decide)
    rw [←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
    change ‖sheetSecond (L'-ref) p‖≤_ at h
    rw [chart_second_sub hL' hR₂] at h
    exact h

#print axioms movingBarrierDisplacement_jet2
#print axioms shifted_moving_upper_lift_jet_near

end
end BasinCrisis
