import NT.Analysis.CrackSupport.RefitInsertion

open Set Filter MeasureTheory
open scoped Interval Topology BigOperators

namespace MumfordShah
noncomputable section

/-- Ordered seam gluing with globally given derivatives. At the seam both
value and derivative must agree, and nowhere else are they compared. -/
theorem seam_branch_derivative {f g df dg : ℝ → ℝ} {b : ℝ}
    (hf : ∀ x, HasDerivAt f (df x) x) (hg : ∀ x, HasDerivAt g (dg x) x)
    (hv : f b=g b) (hd : df b=dg b) (x : ℝ) :
    HasDerivAt (fun t => if t≤b then f t else g t) (if x≤b then df x else dg x) x := by
  rcases lt_trichotomy x b with h|he|h
  · rw [if_pos h.le]
    have hn : ∀ᶠ t in 𝓝 x, t < b := Iio_mem_nhds h
    exact (hf x).congr_of_eventuallyEq (hn.mono fun t ht => if_pos ht.le)
  · subst x
    rw [if_pos le_rfl]
    apply seam_hasDerivAt (hf b) _ hv
    rw [hd]
    exact hg b
  · rw [if_neg (not_le_of_gt h)]
    have hn : ∀ᶠ t in 𝓝 x, b < t := Ioi_mem_nhds h
    exact (hg x).congr_of_eventuallyEq (hn.mono fun t ht => if_neg (not_le_of_gt ht))

theorem uncutRefit_seam {μ : ℝ} (hμ : 0<μ) (j : ℕ) :
    (uncutRefit μ j).f (testRight j) = (uncutRefit μ j).f (testLeft j)+testTwist j ∧
    (uncutRefit μ j).d (testRight j) = (uncutRefit μ j).d (testLeft j) := by
  obtain ⟨h,hd⟩ := twistedRefit_endpoints hμ (test_left_lt_right j) (testTwist j) baseDatum_continuous_refit
  refine ⟨?_,hd⟩
  change (uncutRefit μ j).f (testRight j)-(uncutRefit μ j).f (testLeft j)=testTwist j at h
  linarith only [h]

/-- A single lifted copy of the actual matching-twist optimizer. This makes
it possible to move the seam to the location of any first cut. -/
def uncutLift {μ : ℝ} (hμ : 0<μ) (j : ℕ) : Piece where
  f x := if x≤testRight j then (uncutRefit μ j).f x
    else (uncutRefit μ j).f (x-testPeriod j)+testTwist j
  d x := if x≤testRight j then (uncutRefit μ j).d x
    else (uncutRefit μ j).d (x-testPeriod j)
  derivative x := by
    let u := uncutRefit μ j
    have he : testRight j-testPeriod j=testLeft j := by unfold testPeriod; ring
    have hs (x : ℝ) : HasDerivAt (fun t => u.f (t-testPeriod j)+testTwist j) (u.d (x-testPeriod j)) x := by
      simpa only [Function.comp_def,mul_one] using
        ((u.derivative (x-testPeriod j)).comp x ((hasDerivAt_id x).sub_const (testPeriod j))).add_const (testTwist j)
    exact seam_branch_derivative u.derivative hs
      (by rw [he]; exact (uncutRefit_seam hμ j).1)
      (by rw [he]; exact (uncutRefit_seam hμ j).2) x
  continuous_d := by
    let u := uncutRefit μ j
    have hc : Continuous ((Iic (testRight j)).piecewise u.d (fun x => u.d (x-testPeriod j))) := by
      apply u.continuous_d.piecewise _ (u.continuous_d.comp (continuous_id.sub continuous_const))
      intro t ht
      have h : t=testRight j := mem_singleton_iff.mp (frontier_Iic_subset _ ht)
      subst t
      change u.d (testRight j)=u.d (testRight j-testPeriod j)
      rw [show testRight j-testPeriod j=testLeft j by unfold testPeriod; ring]
      exact (uncutRefit_seam hμ j).2
    exact hc

/-- The lifted optimum solves the actual datum equation even at the old
seam: the additive shifts cancel in the forcing residual. -/
theorem uncutLift_fitted {μ : ℝ} (hμ : 0<μ) (j : ℕ) (a b : ℝ) :
    Fitted μ (liftedTrial j).f (uncutLift hμ j) a b := by
  let u := uncutRefit μ j
  let T := testPeriod j
  let B := testRight j
  let R (x : ℝ) := μ^2*(u.f x-baseDatum x)
  have hR (x : ℝ) : HasDerivAt u.d (R x) x :=
    twistedRefit_second_derivative μ (testLeft j) B (testTwist j) x baseDatum_continuous_refit
  have hs (x : ℝ) : HasDerivAt (fun t => u.d (t-T)) (R (x-T)) x := by
    simpa only [Function.comp_def,mul_one] using
      (hR (x-T)).comp x ((hasDerivAt_id x).sub_const T)
  have hBA : B-T=testLeft j := by dsimp [B,T,testPeriod]; ring
  have hD : u.d B=u.d (B-T) := by rw [hBA]; exact (uncutRefit_seam hμ j).2
  have hV : R B=R (B-T) := by
    rw [hBA]
    have h := (uncutRefit_seam hμ j).1
    change u.f B = u.f (testLeft j)+testTwist j at h
    dsimp only [R,B] at *
    rw [h]
    unfold testTwist
    ring
  intro x _
  have h := seam_branch_derivative hR hs hD hV x
  change HasDerivAt (uncutLift hμ j).d (if x≤B then R x else R (x-T)) x at h
  have he : (if x≤B then R x else R (x-T)) = μ^2*((uncutLift hμ j).f x-(liftedTrial j).f x) := by
    change _ = μ^2*((if x≤B then u.f x else u.f (x-T)+testTwist j) -
      (if x≤B then baseDatum x else baseDatum (x-T)+testTwist j))
    split_ifs <;> (dsimp only [R] <;> ring)
  exact he ▸ h

theorem uncutLift_shift {μ : ℝ} (hμ : 0<μ) (j : ℕ) {x : ℝ}
    (hx : x ∈ Icc (testLeft j) (testRight j)) :
    (uncutLift hμ j).f (x+testPeriod j) = (uncutRefit μ j).f x+testTwist j ∧
      (uncutLift hμ j).d (x+testPeriod j) = (uncutRefit μ j).d x := by
  by_cases he : x=testLeft j
  · subst x
    rw [test_left_add_period]
    simpa only [uncutLift,if_pos le_rfl] using uncutRefit_seam hμ j
  · have hlt : testRight j < x+testPeriod j := by
      have hp := test_left_add_period j
      have hx' := lt_of_le_of_ne hx.1 (Ne.symm he)
      linarith only [hp,hx']
    unfold uncutLift
    simp [not_le_of_gt hlt]

theorem uncutLift_rotated_energy {μ : ℝ} (hμ : 0<μ) (j : ℕ) {x : ℝ}
    (hx : x ∈ Icc (testLeft j) (testRight j)) :
    bulk μ x (x+testPeriod j) (liftedTrial j).f (uncutLift hμ j) = uncutStripCost μ j := by
  let A := testLeft j
  let B := testRight j
  let T := testPeriod j
  let u := uncutRefit μ j
  let U := uncutLift hμ j
  let G := liftedTrial j
  have hAB : A+T=B := test_left_add_period j
  have hBT : B ≤ x+T := by linarith only [hAB,hx.1]
  have hL : bulk μ x B G.f U = bulk μ x B baseDatum u := by
    unfold bulk
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2]
    intro t ht
    have hf : U.f t=u.f t := if_pos ht.2
    have hd : U.d t=u.d t := if_pos ht.2
    have hg : G.f t=baseDatum t := if_pos ht.2
    change (U.d t)^2+μ^2*(U.f t-G.f t)^2=_
    rw [hf,hd,hg]
  have hR : bulk μ B (x+T) G.f U = bulk μ A x baseDatum u := by
    unfold bulk
    rw [← hAB,← intervalIntegral.integral_comp_add_right _ T]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.1]
    intro t ht
    have hmem : t ∈ Icc A B := ⟨ht.1,ht.2.trans hx.2⟩
    obtain ⟨hf,hd⟩ := uncutLift_shift hμ j hmem
    have hg := (lifted_datum_shift j hmem).1
    change (U.d (t+T))^2+μ^2*(U.f (t+T)-liftedBaseDatum j (t+T))^2=_
    rw [hf,hd,hg]
    ring
  change bulk μ x (x+T) G.f U = bulk μ A B baseDatum u
  rw [← bulk_split (c := B) G.continuous U,hL,hR,add_comm,bulk_split baseDatum_continuous_refit u]

/-- The exact energy saving and trace jump for the sole cut of the physical
circle, regardless of where it meets the original fundamental interval. -/
theorem first_physical_cut_exact {μ : ℝ} (hμ : 0<μ) (j : ℕ) {x : ℝ}
    (hx : x ∈ Icc (testLeft j) (testRight j)) :
    let f := wrapRefit μ j x x
    let S := 2*Real.tanh (μ*testPeriod j/2)
    uncutStripCost μ j - refitIntervalCost μ (liftedTrial j) (x,x+testPeriod j) =
       ((uncutRefit μ j).d x)^2*S/μ ∧
       |f.f (x+testPeriod j)-f.f x-testTwist j| = |(uncutRefit μ j).d x| * S/μ := by
  let T := testPeriod j
  let U := uncutLift hμ j
  let G := liftedTrial j
  obtain ⟨hv,hd⟩ := uncutLift_shift hμ j hx
  have hT : 0<T := sub_pos.mpr (test_left_lt_right j)
  have hp : x < x+T := by linarith only [hT]
  have hfv : U.f x = (uncutRefit μ j).f x := if_pos hx.2
  have hfd : U.d x = (uncutRefit μ j).d x := if_pos hx.2
  have hg0 : G.f x = baseDatum x := if_pos hx.2
  have hg1 : G.f (x+T) = baseDatum x+testTwist j := (lifted_datum_shift j hx).1
  have hG : G.f (x+T)-G.f x=testTwist j := by rw [hg0,hg1]; ring
  have hu : U.f (x+T)-U.f x = G.f (x+T)-G.f x := by rw [hv,hfv,hG]; ring
  have hD : U.d (x+T)=U.d x := hd.trans hfd.symm
  have h := fitted_first_cut_exact hμ hp G (uncutLift_fitted hμ j x (x+T)) hD hu
  dsimp only at h
  rw [uncutLift_rotated_energy hμ j hx,hfd,hG,add_sub_cancel_left] at h
  exact h

#print axioms uncutLift_fitted
#print axioms uncutLift_rotated_energy
#print axioms first_physical_cut_exact

end
end MumfordShah
