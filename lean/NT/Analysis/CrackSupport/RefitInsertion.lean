import NT.Analysis.CrackSupport.SliceRefitProfile

open Set Filter MeasureTheory Real
open scoped Interval Topology

namespace MumfordShah
noncomputable section

/-- Zero quadratic defect identifies both the value and slope on the
whole closed fitted interval, including the traces at genuine cuts. -/
theorem defectEnergy_zero_eqOn {μ a b : ℝ} (hμ : 0<μ) (hab : a<b)
    (f u : Piece) (he : defectEnergy μ a b (f.sub u) = 0) :
    EqOn f.f u.f (Icc a b) ∧ EqOn f.d u.d (Icc a b) := by
  let w := f.sub u
  let D (x : ℝ) := (w.d x)^2 + μ^2*(w.f x)^2
  have hD : Continuous D := (w.continuous_d.pow 2).add (continuous_const.mul (w.continuous.pow 2))
  have hpos : ∀ x, 0 ≤ D x := by intro x; dsimp [D]; positivity
  have h0 : (∫ x in a..b, D x) = 0 := he
  have hAE := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
    (Eventually.of_forall hpos) (hD.intervalIntegrable a b)).mp h0
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hAE
  have h₁ : f.f =ᵐ[(volume : Measure ℝ).restrict (Icc a b)] u.f := by
    filter_upwards [hAE] with x hx
    change (f.d x-u.d x)^2+μ^2*(f.f x-u.f x)^2=0 at hx
    by_contra hn
    have hh := mul_pos (sq_pos_of_pos hμ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    linarith only [hx,hh,sq_nonneg (f.d x-u.d x)]
  have h₂ : f.d =ᵐ[(volume : Measure ℝ).restrict (Icc a b)] u.d := by
    filter_upwards [hAE] with x hx
    change (f.d x-u.d x)^2+μ^2*(f.f x-u.f x)^2=0 at hx
    by_contra hn
    have hh := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    linarith only [hx,hh,mul_nonneg (sq_nonneg μ) (sq_nonneg (f.f x-u.f x))]
  exact ⟨Measure.eqOn_Icc_of_ae_eq volume hab.ne h₁ f.continuous.continuousOn u.continuous.continuousOn,
    Measure.eqOn_Icc_of_ae_eq volume hab.ne h₂ f.continuous_d.continuousOn u.continuous_d.continuousOn⟩

theorem neumannRefit_eq_of_minimum {μ a b : ℝ} (hμ : 0<μ) (hab : a<b)
    {G : ℝ → ℝ} (hG : Continuous G) (f : Piece)
    (hmin : bulk μ a b G f ≤ bulk μ a b G (neumannRefit μ a b G hG)) :
    let u := neumannRefit μ a b G hG
    bulk μ a b G f = bulk μ a b G u ∧ EqOn f.f u.f (Icc a b) ∧ EqOn f.d u.d (Icc a b) := by
  let u := neumannRefit μ a b G hG
  obtain ⟨h₁,h₂⟩ := neumannRefit_endpoints hμ hab hG
  have hE := neumann_excess hG (neumannRefit_fitted μ a b hG) h₁ h₂ f
  have hn := defectEnergy_nonneg (μ := μ) hab.le (f.sub u)
  have hz : defectEnergy μ a b (f.sub u) = 0 := by linarith only [hmin,hE,hn]
  exact ⟨by linarith only [hE,hz], defectEnergy_zero_eqOn hμ hab f u hz⟩

/-- Inserting an interior cut: the old and both new energies here are the
actual canonical refit costs, and the jump is their actual trace difference. -/
theorem neumannRefit_insert_exact {μ a c b : ℝ} (hμ : 0<μ) (ha : a<c) (hb : c<b) (G : Piece) :
    let u := neumannRefit μ a b G.f G.continuous
    let uL := neumannRefit μ a c G.f G.continuous
    let uR := neumannRefit μ c b G.f G.continuous
    let S := cothR (μ*(c-a))+cothR (μ*(b-c))
    refitIntervalCost μ G (a,b) - (refitIntervalCost μ G (a,c)+refitIntervalCost μ G (c,b))
        = (u.d c)^2*S/μ ∧ |uR.f c-uL.f c| = |u.d c| *S/μ := by
  have hab := ha.trans hb
  obtain ⟨h₁,h₂⟩ := neumannRefit_endpoints hμ hab G.continuous
  obtain ⟨vL,vR,_,_,hmL,hmR,hbulk,hjump⟩ :=
    insert_cut_between hμ ha hb G.continuous (neumannRefit_fitted μ a b G.continuous) h₁ h₂
  obtain ⟨hBL,hVL,_⟩ := neumannRefit_eq_of_minimum hμ ha G.continuous vL (hmL _)
  obtain ⟨hBR,hVR,_⟩ := neumannRefit_eq_of_minimum hμ hb G.continuous vR (hmR _)
  rw [hBL,hBR] at hbulk
  rw [hVL ⟨ha.le,le_rfl⟩,hVR ⟨le_rfl,hb.le⟩] at hjump
  exact ⟨by simpa only [refitIntervalCost,if_pos hab,if_pos ha,if_pos hb] using hbulk,hjump⟩

/-- The first-cut identity as an identity of the canonical interval refit
and its twist-corrected endpoint traces. The uncut piece may be a lift. -/
theorem fitted_first_cut_exact {μ a b : ℝ} (hμ : 0<μ) (hab : a<b) (G : Piece)
    {u : Piece} (hu : Fitted μ G.f u a b) (hd : u.d b=u.d a)
    (htwist : u.f b-u.f a=G.f b-G.f a) :
    let f := neumannRefit μ a b G.f G.continuous
    let S := 2*tanh (μ*(b-a)/2)
    bulk μ a b G.f u - refitIntervalCost μ G (a,b) = (u.d a)^2*S/μ ∧
      |f.f b-f.f a-(G.f b-G.f a)| = |u.d a| *S/μ := by
  obtain ⟨v,_,hmin,hbulk,hjump⟩ := insert_first_cut hμ hab G.continuous hu hd htwist
  obtain ⟨hB,hV,_⟩ := neumannRefit_eq_of_minimum hμ hab G.continuous v (hmin _)
  rw [hB] at hbulk
  rw [hV ⟨le_rfl,hab.le⟩,hV ⟨hab.le,le_rfl⟩] at hjump
  exact ⟨by simpa only [refitIntervalCost,if_pos hab] using hbulk,hjump⟩

/-- Smooth coordinate and value translation of a fitted piece. -/
def Piece.translate (u : Piece) (T Δ : ℝ) : Piece where
  f x := u.f (x-T)+Δ
  d x := u.d (x-T)
  derivative x := by
    simpa only [Function.comp_def,mul_one] using
      ((u.derivative (x-T)).comp x ((hasDerivAt_id x).sub_const T)).add_const Δ
  continuous_d := u.continuous_d.comp (continuous_id.sub continuous_const)

theorem neumannRefit_shift_traces {μ a b T Δ : ℝ} (hμ : 0<μ) (hab : a<b) {G H : Piece}
    (hG : ∀ x ∈ Icc a b, H.f (x+T)=G.f x+Δ) :
    let u := neumannRefit μ a b G.f G.continuous
    let f := neumannRefit μ (a+T) (b+T) H.f H.continuous
    ∀ x ∈ Icc a b, f.f (x+T)=u.f x+Δ ∧ f.d (x+T)=u.d x := by
  dsimp only
  let u := neumannRefit μ a b G.f G.continuous
  let f := neumannRefit μ (a+T) (b+T) H.f H.continuous
  have hST : a+T<b+T := by linarith only [hab]
  have hCost := refitIntervalCost_shift hμ hG
  have hB := (u.segment a b).shift_bulk (μ := μ) hab.le hG
  change bulk μ (a+T) (b+T) H.f (u.translate T Δ) = bulk μ a b G.f u at hB
  have hmin : bulk μ (a+T) (b+T) H.f (u.translate T Δ) ≤ bulk μ (a+T) (b+T) H.f f := by
    simpa only [hB,refitIntervalCost,if_pos hab,if_pos hST] using hCost.symm.le
  obtain ⟨_,hv,hd⟩ := neumannRefit_eq_of_minimum hμ hST H.continuous (u.translate T Δ) hmin
  intro x hx
  have hx' : x+T ∈ Icc (a+T) (b+T) := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  refine ⟨(hv hx').symm.trans ?_,(hd hx').symm.trans ?_⟩ <;> simp [Piece.translate,u]

theorem liftedTrial_refit_shift_traces {μ a b : ℝ} (hμ : 0<μ) (hab : a<b) (j : ℕ)
    (ha : testLeft j ≤ a) (hb : b ≤ testRight j) :
    ∀ x ∈ Icc a b,
      (middleRefit μ j (a+testPeriod j) (b+testPeriod j)).f (x+testPeriod j) =
        (middleRefit μ j a b).f x+testTwist j ∧
      (middleRefit μ j (a+testPeriod j) (b+testPeriod j)).d (x+testPeriod j) =
        (middleRefit μ j a b).d x := by
  apply neumannRefit_shift_traces (T := testPeriod j) (Δ := testTwist j) (G := liftedTrial j) (H := liftedTrial j) hμ hab
  intro x hx
  have hmem : x ∈ Icc (testLeft j) (testRight j) := ⟨ha.trans hx.1,hx.2.trans hb⟩
  change liftedBaseDatum j (x+testPeriod j) = liftedBaseDatum j x + testTwist j
  rw [(lifted_datum_shift j hmem).1,liftedBaseDatum,if_pos hmem.2]

#print axioms neumannRefit_insert_exact
#print axioms fitted_first_cut_exact
#print axioms liftedTrial_refit_shift_traces

end
end MumfordShah
