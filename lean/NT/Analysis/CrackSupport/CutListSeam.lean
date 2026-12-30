import NT.Analysis.CrackSupport.CutListCompact

open Set MeasureTheory
open scoped Interval BigOperators

namespace MumfordShah
noncomputable section

theorem test_left_add_period (j : ℕ) : testLeft j + testPeriod j = testRight j := by
  unfold testPeriod
  ring

/-- Changing the representative of the cut interval by a translation and the
same datum/fit value shift leaves its bulk energy unchanged. -/
def SegmentFit.shift {a b : ℝ} (v : SegmentFit a b) (T Δ : ℝ) :
    SegmentFit (a+T) (b+T) where
  f x := v.f (x-T) + Δ
  d x := v.d (x-T)
  cont := (v.cont.comp (continuous_id.sub continuous_const).continuousOn
    (fun x hx => by
      change x-T ∈ Icc a b
      exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)).add continuousOn_const
  derivative x hx := by
    have he : x-T ∈ Ioo a b := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    simpa only [Function.comp_def,mul_one] using
      ((v.derivative (x-T) he).comp x ((hasDerivAt_id x).sub_const T)).add_const Δ
  d_int := by simpa only [add_sub_cancel_right] using v.d_int.comp_sub_right T
  sq_int := by simpa only [add_sub_cancel_right] using v.sq_int.comp_sub_right T

theorem SegmentFit.shift_bulk {a b T Δ μ : ℝ} (hab : a≤b)
    (v : SegmentFit a b) {G H : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, H (x+T) = G x + Δ) :
    (v.shift T Δ).bulk μ H = v.bulk μ G := by
  unfold SegmentFit.bulk
  rw [← intervalIntegral.integral_comp_add_right _ T]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro x hx
  change (v.d (x+T-T))^2+μ^2*(v.f (x+T-T)+Δ-H (x+T))^2 =
    (v.d x)^2+μ^2*(v.f x-G x)^2
  rw [add_sub_cancel_right,h x hx]
  ring

def SegmentFit.reindex {a b a' b' : ℝ} (v : SegmentFit a b)
    (ha : a=a') (hb : b=b') : SegmentFit a' b' := ha ▸ hb ▸ v

@[simp] theorem SegmentFit.reindex_bulk {a b a' b' μ : ℝ} (v : SegmentFit a b)
    (ha : a=a') (hb : b=b') (G : ℝ → ℝ) :
    (v.reindex ha hb).bulk μ G = v.bulk μ G := by
  subst a'
  subst b'
  rfl

theorem refitIntervalCost_shift {μ a b T Δ : ℝ} (hμ : 0<μ) {G H : Piece}
    (h : ∀ x ∈ Icc a b, H.f (x+T) = G.f x + Δ) :
    refitIntervalCost μ H (a+T,b+T) = refitIntervalCost μ G (a,b) := by
  by_cases hab : a<b
  · have hST : a+T < b+T := by linarith only [hab]
    let u := (neumannRefit μ a b G.f G.continuous).segment a b
    let w := (neumannRefit μ (a+T) (b+T) H.f H.continuous).segment (a+T) (b+T)
    have hG : refitIntervalCost μ G (a,b) = u.bulk μ G.f := if_pos hab
    have hH : refitIntervalCost μ H (a+T,b+T) = w.bulk μ H.f := if_pos hST
    apply le_antisymm
    · rw [hH,hG,← u.shift_bulk hab.le h]
      exact neumannRefit_minimizes_weak hμ hST H.continuous _
    · let z := w.shift (-T) (-Δ)
      have ha : a+T+(-T)=a := by ring
      have hb : b+T+(-T)=b := by ring
      let v : SegmentFit a b := z.reindex ha hb
      have hv : v.bulk μ G.f = z.bulk μ G.f := SegmentFit.reindex_bulk z ha hb G.f
      have hh (x : ℝ) (hx : x ∈ Icc (a+T) (b+T)) : G.f (x+(-T)) = H.f x + (-Δ) := by
        have hmem : x+(-T) ∈ Icc a b := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
        have h0 := h (x+(-T)) hmem
        rw [show x+(-T)+T=x by ring] at h0
        linarith only [h0]
      rw [hG,hH,← w.shift_bulk hST.le hh,← hv]
      exact neumannRefit_minimizes_weak hμ hab G.continuous v
  · exact (if_neg (show ¬ a+T < b+T by exact fun hx => hab (lt_of_add_lt_add_right hx))).trans
      (if_neg hab).symm

theorem liftedTrial_cost_shift {μ a b : ℝ} (hμ : 0<μ) (j : ℕ)
    (ha : testLeft j ≤ a) (hb : b ≤ testRight j) :
    refitIntervalCost μ (liftedTrial j) (a+testPeriod j,b+testPeriod j) =
      refitIntervalCost μ (liftedTrial j) (a,b) := by
  apply refitIntervalCost_shift (Δ := testTwist j) hμ
  intro x hx
  have hmem : x ∈ Icc (testLeft j) (testRight j) := ⟨ha.trans hx.1,hx.2.trans hb⟩
  change liftedBaseDatum j (x+testPeriod j) = liftedBaseDatum j x + testTwist j
  rw [(lifted_datum_shift j hmem).1, liftedBaseDatum, if_pos hmem.2]

/-- A wrap competitor may turn through the identified seam with different
one-sided derivatives. The exact excess still holds because its values agree
there, so the two boundary flux terms cancel. -/
theorem neumannRefit_joined_excess {μ a c b : ℝ} (hμ : 0<μ)
    (hac : a≤c) (hcb : c≤b) (hab : a<b) {G : ℝ → ℝ} (hG : Continuous G)
    (v : SegmentFit a c) (w : SegmentFit c b) (hjoin : v.f c = w.f c) :
    v.bulk μ G + w.bulk μ G - bulk μ a b G (neumannRefit μ a b G hG) =
      (let u := neumannRefit μ a b G hG
       (∫ t in a..c, v.excessDensity μ u t) + ∫ t in c..b, w.excessDensity μ u t) := by
  let u := neumannRefit μ a b G hG
  have hu : Fitted μ G u a b := neumannRefit_fitted μ a b hG
  have hv := v.bulk_sub_refit hac hG (u := u) (fun x hx => hu x (by
    rw [uIcc_of_le hac] at hx
    rw [uIcc_of_le hab.le]
    exact ⟨hx.1,hx.2.trans hcb⟩))
  have hw := w.bulk_sub_refit hcb hG (u := u) (fun x hx => hu x (by
    rw [uIcc_of_le hcb] at hx
    rw [uIcc_of_le hab.le]
    exact ⟨hac.trans hx.1,hx.2⟩))
  have hs := bulk_split (μ := μ) (a := a) (c := c) (b := b) hG u
  obtain ⟨ha,hb⟩ : u.d a = 0 ∧ u.d b = 0 := neumannRefit_endpoints hμ hab hG
  simp only [ha,hjoin,zero_mul,sub_zero] at hv
  rw [hb,zero_mul] at hw
  change v.bulk μ G + w.bulk μ G - bulk μ a b G u = _
  linarith only [hv,hw,hs]

theorem neumannRefit_joined_minimum {μ a c b : ℝ} (hμ : 0<μ)
    (hac : a≤c) (hcb : c≤b) (hab : a<b) {G : ℝ → ℝ} (hG : Continuous G)
    (v : SegmentFit a c) (w : SegmentFit c b) (hjoin : v.f c = w.f c) :
    bulk μ a b G (neumannRefit μ a b G hG) ≤ v.bulk μ G + w.bulk μ G := by
  have h := neumannRefit_joined_excess hμ hac hcb hab hG v w hjoin
  exact sub_nonneg.mp (h.symm ▸ add_nonneg (v.nonneg_excess hac _) (w.nonneg_excess hcb _))

#print axioms liftedTrial_cost_shift
#print axioms neumannRefit_joined_excess

end
end MumfordShah
