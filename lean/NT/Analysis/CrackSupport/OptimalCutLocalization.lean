import NT.Analysis.CrackSupport.CircularCutInsertion
import NT.Analysis.CrackSupport.CutLocalizationCalculus

open Set Filter Real
open scoped Topology

namespace MumfordShah
noncomputable section

theorem splitBulkSaving_exact {μ a b x : ℝ} (hμ : 0<μ) (j : ℕ) (hx : x ∈ Ioo a b) :
    splitBulkSaving μ j a x b = ((middleRefit μ j a b).d x)^2*splitWeight μ a b x/μ := by
  have h := (neumannRefit_insert_exact hμ hx.1 hx.2 (liftedTrial j)).1
  change _ = ((middleRefit μ j a b).d x)^2*splitWeight μ a b x/μ at h
  dsimp only [splitBulkSaving]
  linarith only [h]

/-- Once a cut has been deleted, every point of its old incident interval
is a valid reinsertion location. Optimality is therefore a genuine local
maximum of the analytic saving, with gain at least the cut price. -/
theorem optimal_split_has_large_slope {μ a b x oldCost deletedCost : ℝ} (hμ : 0<μ) (j : ℕ)
    (hx : x ∈ Ioo a b) (hmin : ∀ q : StripTrialChoice j, oldCost ≤ stripTrialCost μ j q)
    (hDel : oldCost≤deletedCost)
    (hDiff : deletedCost-oldCost=splitBulkSaving μ j a x b-2/μ)
    (hGen : ∀ t ∈ Ioo a b, ∃ p : StripTrialChoice j,
      stripTrialCost μ j p=deletedCost+2/μ-splitBulkSaving μ j a t b) :
    1 < liftedSlope j x := by
  let u := middleRefit μ j a b
  have hpx : 2/μ ≤ splitBulkSaving μ j a x b := by linarith only [hDel,hDiff]
  rw [splitBulkSaving_exact hμ j hx] at hpx
  have hPrice := (div_le_div_iff_of_pos_right hμ).mp hpx
  have hMax : IsLocalMax (fun t => (u.d t)^2*splitWeight μ a b t) x := by
    have hn : ∀ᶠ t in 𝓝 x, t ∈ Ioo a b := isOpen_Ioo.mem_nhds hx
    filter_upwards [hn] with t ht
    obtain ⟨p,hp⟩ := hGen t ht
    have hm := hmin p
    rw [hp] at hm
    have ht' : splitBulkSaving μ j a t b≤ splitBulkSaving μ j a x b := by linarith only [hm,hDiff]
    rw [splitBulkSaving_exact hμ j ht,splitBulkSaving_exact hμ j hx] at ht'
    exact (div_le_div_iff_of_pos_right hμ).mp ht'
  have hab : a<b := hx.1.trans hx.2
  exact slope_gt_one_at_split_gain_max hμ hx (neumannRefit_fitted μ a b (liftedTrial j).continuous)
    (liftedBaseDatum_derivative j x) (middleRefit_slope_bounds hμ hab j x (Ioo_subset_Icc_self hx)).1 hMax hPrice

theorem slope_gt_one_localizes {j : ℕ} {x : ℝ}
    (hIn : x ∈ Icc (testLeft j) (testRight j)) (hSlope : 1<slope x) :
    x ∈ Ioo (center j-radius j) (center j+radius j) := by
  have hL := hIn.1
  have hR := hIn.2
  unfold testLeft at hL
  unfold testRight at hR
  have hr := radius_pos j
  have hHalo : InHalo j x := abs_lt.mpr ⟨by linarith only [hL,hr],by linarith only [hR,hr]⟩
  suffices h : |x-center j|<radius j by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp h
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  by_contra! h
  have hq : 1≤|(x-center j)/radius j| := by
    rwa [abs_div,abs_of_pos hr,le_div_iff₀ hr,one_mul]
  rw [local_slope hHalo,slopeTerm,bump.zero _ hq,mul_zero,zero_sub] at hSlope
  have hn := mul_nonneg (pow_nonneg (eta_pos j).le 3) (halo.nonneg ((x-center j)/radius j))
  linarith only [hSlope,hn]

theorem optimal_interior_cut_localized {μ : ℝ} (hμ : 0<μ) (j n : ℕ)
    (c : Fin (n+3) → ℝ) (hc : c ∈ orderedStripLists j (n+2)) (hs : StrictMono c)
    (hmin : ∀ q : StripTrialChoice j, orderedStripCost μ j (n+2) c≤ stripTrialCost μ j q)
    (i : Fin (n+1)) :
    c i.castSucc.succ ∈ Ioo (center j-radius j) (center j+radius j) := by
  let k := i.castSucc.succ
  let d (l : Fin (n+2)) := c (k.succAbove l)
  let a := c i.castSucc.castSucc
  let x := c i.castSucc.succ
  let b := c i.succ.succ
  have hd := orderedStripLists.remove hc k
  let p : StripTrialChoice j := some ⟨n+1,⟨d,hd⟩⟩
  have hDel := hmin p
  have hDiff := orderedStripCost_delete_interior μ j n c i
  have ha : d i.castSucc=a := by dsimp [d,k,a]; rw [Fin.succAbove_succ_self]
  have hb : d i.succ=b := by
    dsimp [d,k,b]
    have h : i.castSucc.succ ≤ i.succ.castSucc := by rw [Fin.succ_castSucc]
    rw [Fin.succAbove_of_le_castSucc _ _ h]
  have hx : x ∈ Ioo a b := ⟨hs Fin.castSucc_lt_succ,hs (Fin.succ_lt_succ_iff.mpr Fin.castSucc_lt_succ)⟩
  have hGen (t : ℝ) (ht : t ∈ Ioo a b) : ∃ p : StripTrialChoice j,
      stripTrialCost μ j p=orderedStripCost μ j (n+1) d+2/μ-splitBulkSaving μ j a t b := by
    have hm : t ∈ Ioo (d i.castSucc) (d i.succ) := by rw [ha,hb]; exact ht
    have h := stripTrial_insert_internal μ j n d hd i hm
    rw [ha,hb] at h
    exact h
  have h' : 1 < liftedSlope j x := optimal_split_has_large_slope hμ j hx hmin hDel hDiff hGen
  have hx' : x ∈ Icc (testLeft j) (testRight j) := orderedStripLists.bounds hc i.castSucc.succ
  have hs' : liftedSlope j x=slope x := if_pos hx'.2
  exact slope_gt_one_localizes hx' (hs' ▸ h')

theorem optimal_first_cut_localized {μ : ℝ} (hμ : 0<μ) (j n : ℕ)
    (c : Fin (n+2) → ℝ) (hc : c ∈ orderedStripLists j (n+1)) (hs : StrictMono c)
    (hwrap : c (Fin.last (n+1))<c 0+testPeriod j)
    (hmin : ∀ q : StripTrialChoice j, orderedStripCost μ j (n+1) c≤ stripTrialCost μ j q) :
    c 0 ∈ Ioo (center j-radius j) (center j+radius j) := by
  let d (i : Fin (n+1)) := c i.succ
  let a := c (Fin.last (n+1))
  let x := c 0+testPeriod j
  let b := c (0 : Fin (n+1)).succ+testPeriod j
  have hd : d ∈ orderedStripLists j n := by
    simpa only [Fin.succAbove_zero] using orderedStripLists.remove hc 0
  let p : StripTrialChoice j := some ⟨n,⟨d,hd⟩⟩
  have hDel := hmin p
  have hDiff := orderedStripCost_delete_first hμ j n c hc
  have hb : x<b := by
    have h : c 0 < c (0 : Fin (n+1)).succ := hs (Fin.succ_pos _)
    change c 0+testPeriod j < c (0 : Fin (n+1)).succ+testPeriod j
    linarith only [h]
  have ha : d (Fin.last n)=a := congrArg c (Fin.succ_last n)
  have hGen (t : ℝ) (ht : t ∈ Ioo a b) : ∃ p : StripTrialChoice j,
      stripTrialCost μ j p=orderedStripCost μ j n d+2/μ-splitBulkSaving μ j a t b := by
    have hm : t ∈ Ioo (d (Fin.last n)) (d 0+testPeriod j) := by rw [ha]; exact ht
    have h := stripTrial_insert_wrap hμ j n d hd hm
    rw [ha] at h
    exact h
  have h' : 1<liftedSlope j x :=
    optimal_split_has_large_slope hμ j ⟨hwrap,hb⟩ hmin hDel hDiff hGen
  have hx' := orderedStripLists.bounds hc 0
  have hS := (lifted_datum_shift j hx').2
  exact slope_gt_one_localizes hx' (hS ▸ h')

theorem optimal_last_cut_localized {μ : ℝ} (hμ : 0<μ) (j n : ℕ)
    (c : Fin (n+2) → ℝ) (hc : c ∈ orderedStripLists j (n+1)) (hs : StrictMono c)
    (hwrap : c (Fin.last (n+1))<c 0+testPeriod j)
    (hmin : ∀ q : StripTrialChoice j, orderedStripCost μ j (n+1) c≤ stripTrialCost μ j q) :
    c (Fin.last (n+1)) ∈ Ioo (center j-radius j) (center j+radius j) := by
  let d (i : Fin (n+1)) := c i.castSucc
  let a := c (Fin.last n).castSucc
  let x := c (Fin.last (n+1))
  let b := c 0+testPeriod j
  have hd : d ∈ orderedStripLists j n := by
    simpa only [Fin.succAbove_last] using orderedStripLists.remove hc (Fin.last (n+1))
  let p : StripTrialChoice j := some ⟨n,⟨d,hd⟩⟩
  have hDel := hmin p
  have hDiff := orderedStripCost_delete_last μ j n c
  have ha : a<x := hs (Fin.castSucc_lt_last _)
  have h₀ : d 0=c 0 := congrArg c Fin.castSucc_zero
  have hGen (t : ℝ) (ht : t ∈ Ioo a b) : ∃ p : StripTrialChoice j,
      stripTrialCost μ j p=orderedStripCost μ j n d+2/μ-splitBulkSaving μ j a t b := by
    have hm : t ∈ Ioo (d (Fin.last n)) (d 0+testPeriod j) := by rw [h₀]; exact ht
    have h := stripTrial_insert_wrap hμ j n d hd hm
    rw [h₀] at h
    exact h
  have h' : 1<liftedSlope j x :=
    optimal_split_has_large_slope hμ j ⟨ha,hwrap⟩ hmin hDel hDiff hGen
  have hx' : x ∈ Icc (testLeft j) (testRight j) := orderedStripLists.bounds hc (Fin.last (n+1))
  have hs' : liftedSlope j x=slope x := if_pos hx'.2
  exact slope_gt_one_localizes hx' (hs' ▸ h')

#print axioms optimal_split_has_large_slope
#print axioms optimal_interior_cut_localized
#print axioms optimal_first_cut_localized
#print axioms optimal_last_cut_localized

def onlyCutWeight (μ : ℝ) (j : ℕ) : ℝ := 2*tanh (μ*testPeriod j/2)

theorem only_cut_cost_exact {μ : ℝ} (hμ : 0<μ) (j : ℕ) (c : Fin 1 → ℝ)
    (hx : c 0 ∈ Icc (testLeft j) (testRight j)) :
    orderedStripCost μ j 0 c =
      uncutStripCost μ j+2/μ-((uncutRefit μ j).d (c 0))^2*onlyCutWeight μ j/μ := by
  rw [orderedStripCost_single]
  have h := (first_physical_cut_exact hμ j hx).1
  unfold onlyCutWeight
  linarith only [h]

/-- A candidate first cut anywhere in the doubled interval has the
canonical first-cut cost, after mapping back into the fundamental strip.
This provides the two-sided comparison at a seam representative. -/
theorem only_cut_trial_cost_in_lift {μ : ℝ} (hμ : 0<μ) (j : ℕ) {t : ℝ}
    (ht : t ∈ Icc (testLeft j) (testRight j+testPeriod j)) :
    ∃ p : StripTrialChoice j, stripTrialCost μ j p =
      uncutStripCost μ j+2/μ-((uncutLift hμ j).d t)^2*onlyCutWeight μ j/μ := by
  let A := testLeft j
  let B := testRight j
  let T := testPeriod j
  have hAB : A+T=B := test_left_add_period j
  have hX : ∃ x ∈ Icc A B, (uncutLift hμ j).d t=(uncutRefit μ j).d x := by
    by_cases h : t≤B
    · exact ⟨t,⟨ht.1,h⟩,if_pos h⟩
    · let x := t-T
      have hn : B<t := lt_of_not_ge h
      have hR : t≤B+T := ht.2
      have hx : x ∈ Icc A B := ⟨by dsimp only [x]; linarith only [hn,hAB],by dsimp only [x]; linarith only [hR]⟩
      have he : x+T=t := by dsimp only [x]; ring
      exact ⟨x,hx,he ▸ (uncutLift_shift hμ j hx).2⟩
  obtain ⟨x,hx,he⟩ := hX
  let c : Fin 1 → ℝ := fun _ => x
  have hc : c ∈ orderedStripLists j 0 := ⟨mem_pi.mpr (fun _ _ => hx),fun _ _ _ => le_rfl⟩
  let p : StripTrialChoice j := some ⟨0,⟨c,hc⟩⟩
  refine ⟨p,?_⟩
  change orderedStripCost μ j 0 c = _
  rw [he]
  exact only_cut_cost_exact hμ j c hx

/-- Even when the only cut is represented at the seam, its energy is
compared on a full neighborhood using the once-lifted periodic refit. -/
theorem optimal_only_cut_localized {μ : ℝ} (hμ : 0<μ) (j : ℕ)
    (c : Fin 1 → ℝ) (hc : c ∈ orderedStripLists j 0)
    (hmin : ∀ q : StripTrialChoice j, orderedStripCost μ j 0 c≤ stripTrialCost μ j q) :
    c 0 ∈ Ioo (center j-radius j) (center j+radius j) := by
  let A := testLeft j
  let B := testRight j
  let T := testPeriod j
  let x := c 0
  let z := if x=A then x+T else x
  let U := uncutLift hμ j
  let G := liftedTrial j
  let S := onlyCutWeight μ j
  have hAB : A+T=B := test_left_add_period j
  have hT : 0<T := sub_pos.mpr (test_left_lt_right j)
  have hx : x ∈ Icc A B := orderedStripLists.bounds hc 0
  have hz : z ∈ Ioo A (B+T) := by
    by_cases h : x=A
    · dsimp only [z]
      rw [if_pos h,h,hAB]
      exact ⟨test_left_lt_right j,by linarith only [hT]⟩
    · dsimp only [z]
      rw [if_neg h]
      have hL : A<x := lt_of_le_of_ne hx.1 (Ne.symm h)
      exact ⟨hL,lt_add_of_le_of_pos hx.2 hT⟩
  have hD : U.d z = (uncutRefit μ j).d x := by
    by_cases h : x=A
    · change U.d (if x=A then x+T else x) = _
      rw [if_pos h]
      exact (uncutLift_shift hμ j hx).2
    · change U.d (if x=A then x+T else x) = _
      rw [if_neg h]
      exact if_pos hx.2
  have hSlope : liftedSlope j z=slope x := by
    by_cases h : x=A
    · change liftedSlope j (if x=A then x+T else x) = _
      rw [if_pos h]
      exact (lifted_datum_shift j hx).2
    · change liftedSlope j (if x=A then x+T else x) = _
      rw [if_neg h]
      exact if_pos hx.2
  have hS : 0<S := by
    have hp : 0<μ*T/2 := by positivity
    dsimp only [S,onlyCutWeight]
    rw [tanh_eq_sinh_div_cosh]
    exact mul_pos (by norm_num) (div_pos (sinh_pos_iff.mpr hp) (cosh_pos _))
  have hS₂ : S<2 := by have h := tanh_lt_one (μ*T/2); dsimp only [S,onlyCutWeight]; linarith only [h]
  have hOld : orderedStripCost μ j 0 c = uncutStripCost μ j+2/μ-(U.d z)^2*S/μ := by
    rw [hD]
    exact only_cut_cost_exact hμ j c hx
  have hNone : orderedStripCost μ j 0 c≤uncutStripCost μ j := hmin none
  have hp : 2/μ≤(U.d z)^2*S/μ := by linarith only [hOld,hNone]
  have hPrice := (div_le_div_iff_of_pos_right hμ).mp hp
  have hMax : IsLocalMax (fun t => (U.d t)^2) z := by
    have hn : ∀ᶠ t in 𝓝 z, t ∈ Ioo A (B+T) := isOpen_Ioo.mem_nhds hz
    filter_upwards [hn] with t ht
    obtain ⟨p,hp⟩ := only_cut_trial_cost_in_lift hμ j (Ioo_subset_Icc_self ht)
    have hm := hmin p
    change stripTrialCost μ j p=uncutStripCost μ j+2/μ-(U.d t)^2*S/μ at hp
    rw [hOld,hp] at hm
    have hh : (U.d t)^2*S/μ≤(U.d z)^2*S/μ := by linarith only [hm]
    have hh' := (div_le_div_iff_of_pos_right hμ).mp hh
    by_contra! he
    exact (not_lt_of_ge hh') (mul_lt_mul_of_pos_right he hS)
  have hU (t : ℝ) : HasDerivAt U.d (μ^2*(U.f t-G.f t)) t :=
    uncutLift_fitted hμ j t t t (by simp)
  have hV : 0≤U.d z := by
    rw [hD]
    exact ((baseDatum_twisted_bounds hμ (test_left_lt_right j)).1 x hx).1
  have hG := slope_gt_one_at_periodic_gain_max hμ hS hS₂
    (Eventually.of_forall hU) (liftedBaseDatum_derivative j z) hV hMax hPrice
  exact slope_gt_one_localizes hx (hSlope ▸ hG)

/-- Every optimal circular list has all cuts strictly inside its bump,
with no inherited cut at the identified seam. -/
theorem optimal_ordered_strip_cuts_localized {μ : ℝ} (hμ : 0<μ) (j n : ℕ)
    (c : Fin (n+1) → ℝ) (hc : c ∈ orderedStripLists j n)
    (hmin : ∀ q : StripTrialChoice j, orderedStripCost μ j n c≤ stripTrialCost μ j q) :
    ∀ i, c i ∈ Ioo (center j-radius j) (center j+radius j) := by
  let p : StripTrialChoice j := some ⟨n,⟨c,hc⟩⟩
  have h := stripTrialCost_minimizer_distinct hμ j (p := p) hmin
  change StrictMono c ∧ c (Fin.last n)<c 0+testPeriod j at h
  intro i
  cases n with
  | zero =>
    have he : i=0 := by apply Fin.ext; change i.val=0; have hi : i.val<1 := i.isLt; omega
    rw [he]
    exact optimal_only_cut_localized hμ j c hc hmin
  | succ n =>
    by_cases h0 : i=0
    · rw [h0]
      exact optimal_first_cut_localized hμ j n c hc h.1 h.2 hmin
    by_cases ht : i=Fin.last (n+1)
    · rw [ht]
      exact optimal_last_cut_localized hμ j n c hc h.1 h.2 hmin
    cases n with
    | zero =>
      have h1 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
      have h2 : i.val ≠ 1 := fun h => ht (Fin.ext h)
      omega
    | succ n =>
      have h1 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
      have h2 : i.val ≠ n+2 := fun h => ht (Fin.ext h)
      let k : Fin (n+1) := ⟨i.val-1,by omega⟩
      have he : i=k.castSucc.succ := by apply Fin.ext; change i.val=i.val-1+1; omega
      rw [he]
      exact optimal_interior_cut_localized hμ j n c hc h.1 hmin k

#print axioms optimal_only_cut_localized
#print axioms optimal_ordered_strip_cuts_localized


end
end MumfordShah
