import Witness.FiniteFlipVelocity
import Witness.NeutralLocalization

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

variable {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c)
    (hLam : g.lam≤5)

include hp hn hc D hLam

set_option maxHeartbeats 520000 in
theorem moving_contact {s x : ℝ} (hs : s∈Ioo (14/100:ℝ) (16/100)) (hx : x∈well)
    {ns : ℕ→ℕ} {ss xs : ℕ→ℝ}
    (hns : Tendsto ns atTop atTop) (hss : Tendsto ss atTop (𝓝[trialBand] s))
    (hxs : Tendsto xs atTop (𝓝 x)) :
    let A := g.trialAmplitude c
    Tendsto (fun w : ℝ×ℕ =>
      slope A s w.1*finiteContact (timeReturn G g.lam (ns w.2)) (A (ss w.2)) (xs w.2)-
        contactForm (g.orbit 32 s) (slope (g.orbit 32) s w.1) x) (twoScale s) (𝓝 0) := by
  let F := fun j => flipReturn g G c (ns j) (ss j)
  let H := limitMap g s
  let y := H x
  let ys := fun j => F j (xs j)
  let A := g.trialAmplitude c
  let V := fun j => timeVelocity (timeReturn G g.lam (ns j)) (A (ss j))
  let W := fun t => lanfordRealCoeffDirection (slope (g.orbit 32) s t)
  have hsi := Ioo_subset_Icc_self hs
  have hx' := well_sub x hx
  have hy : y∈Ioo (0:ℝ) 1 := reference_image_between_zero_one g hp hn hsi hx
  have hy' : y∈Ioo (-1:ℝ) 1 := ⟨(by norm_num : (-1:ℝ)<0).trans hy.1,hy.2⟩
  obtain ⟨hys,hA⟩ := actual_flip_moving_C1 g hp hn hc D hsi hx'.1 hx'.2.ne hns hss hxs
  have hys' : Tendsto ys atTop (𝓝 y) := hys
  have hB := (actual_flip_moving_C1 g hp hn hc D hsi hy' hy.1.ne' hns hss hys').2
  have hC := moving_second g hp hn hc D hsi hx'.1 hx'.2.ne hns hss hxs
  have hD := moving_second g hp hn hc D hsi hy' hy.1.ne' hns hss hys'
  obtain ⟨hu,hw⟩ := moving_velocity g hp hn hc D hLam hs hx'.1 hx'.2.ne hns hss hxs
  obtain ⟨hv,hz⟩ := moving_velocity g hp hn hc D hLam hs hy' hy.1.ne' hns hss hys'
  obtain ⟨B,hBd⟩ := reference_chords_bounded g hp hn s
  have hbound : ∀ᶠ w in twoScale s, ‖slope (g.orbit 32) s w.1‖≤B := by
    have hsub : 𝓝[>] s≤𝓝[Icc (14/100:ℝ) (16/100)] s := by
      rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs.1 hs.2)]
      exact nhdsWithin_le_nhds
    filter_upwards [(twoScale_first s).eventually (hBd.filter_mono hsub),
      (twoScale_first s).eventually self_mem_nhdsWithin] with w ht hlt
    exact ht (ne_of_gt hlt)
  have hV (z : ℝ) (hi : |z|<1) :
      IsBoundedUnder (· ≤ ·) (twoScale s) (norm ∘ fun w => W w.1 z) ∧
      IsBoundedUnder (· ≤ ·) (twoScale s) (norm ∘ fun w => deriv (W w.1) z) := by
    constructor
    · apply isBoundedUnder_of_eventually_le (a:=2*B)
      filter_upwards [hbound] with w ht
      rw [comp_apply,Real.norm_eq_abs]
      exact (direction_bounds (slope (g.orbit 32) s w.1) hi).1.trans (by linarith only [ht])
    · apply isBoundedUnder_of_eventually_le (a:=2*B)
      filter_upwards [hbound] with w ht
      rw [comp_apply,Real.norm_eq_abs]
      exact (direction_bounds (slope (g.orbit 32) s w.1) hi).2.trans (by linarith only [ht])
  obtain ⟨hU,hW⟩ := hV x (abs_lt.mpr hx'.1)
  obtain ⟨hY,hZ⟩ := hV y (abs_lt.mpr hy')
  have h := contact_jet_comparison (l:=twoScale s)
    (a:=deriv H x) (b:=deriv H y) (c:=deriv (deriv H) x) (d:=deriv (deriv H) y)
    (A:=fun w => deriv (F w.2) (xs w.2)) (B:=fun w => deriv (F w.2) (ys w.2))
    (C:=fun w => deriv (deriv (F w.2)) (xs w.2))
    (D:=fun w => deriv (deriv (F w.2)) (ys w.2)) (L:=fun w : ℝ×ℕ => slope A s w.1)
    (U:=fun w => V w.2 (xs w.2)) (V:=fun w => V w.2 (ys w.2))
    (W:=fun w => deriv (V w.2) (xs w.2)) (Z:=fun w => deriv (V w.2) (ys w.2))
    (U':=fun w => W w.1 x) (V':=fun w => W w.1 y)
    (W':=fun w => deriv (W w.1) x) (Z':=fun w => deriv (W w.1) y)
    (hA.comp (twoScale_second s)) (hB.comp (twoScale_second s))
    (hC.comp (twoScale_second s)) (hD.comp (twoScale_second s))
    hu hv hw hz hU hY hW hZ
  simpa only [contactJet,contactForm,finiteContact,comp_def,A,F,V,W,y,H,ys,
    flipReturn,timeReturn,limitMap] using h

#print axioms moving_contact
end
end FeigenbaumTangency.LanfordFlipBox
