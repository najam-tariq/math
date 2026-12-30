import NT.Analysis.CrackSupport.NearOptimalCut

open Set

namespace MumfordShah
noncomputable section

/-- The actual profile on the two sides of one circular cut, viewed in
the cut's coordinate chart. This records the two traces used in the
notch energy argument. -/
structure LocalCutProfile (u : ℝ → ℝ) (μ x : ℝ) where
  a : ℝ
  b : ℝ
  L : Piece
  R : Piece
  sameLeft : EqOn u L.f (Ioo a x)
  sameRight : EqOn u R.f (Ioo x b)
  leftSlope : ∀ t ∈ Icc a x, 0≤L.d t ∧ L.d t≤2
  rightSlope : ∀ t ∈ Icc x b, 0≤R.d t ∧ R.d t≤2
  jump : 1/μ ≤ |R.f x-L.f x|
  leftSpace : 1/(16*μ) ≤ x-a
  rightSpace : 1/(16*μ) ≤ b-x

theorem near_cut_profile_interior {μ κ : ℝ} (hμ : 0<μ) (j n : ℕ)
    (c : Fin (n+3) → ℝ) (hc : c ∈ orderedStripLists j (n+2))
    (hs : StrictMono c) (k : Fin (n+1)) (hκ : κ≤1/μ)
    (hnear : orderedStripCost μ j (n+2) c ≤ testReferenceCost hμ j+κ) :
    Nonempty (LocalCutProfile (cutRefitValue μ j (n+2) c) μ (c k.castSucc.succ)) := by
  let a := c k.castSucc.castSucc
  let x := c k.castSucc.succ
  let b := c k.succ.succ
  have hxa : a<x := hs Fin.castSucc_lt_succ
  have hxb : x<b := hs (Fin.succ_lt_succ_iff.mpr Fin.castSucc_lt_succ)
  obtain ⟨hj,hL,hR⟩ := near_reference_interior_cut hμ j n c hc hs k hκ hnear
  refine ⟨⟨a,b,middleRefit μ j a x,middleRefit μ j x b,?_,?_,
    middleRefit_slope_bounds hμ hxa j,middleRefit_slope_bounds hμ hxb j,hj,hL,hR⟩⟩
  · exact fun t ht => cutRefitValue_middle μ j (n+2) c hs.monotone k.castSucc ht
  · have he : k.succ.castSucc=k.castSucc.succ := (Fin.succ_castSucc k).symm
    intro t ht
    have ht' : t ∈ Ioo (c k.succ.castSucc) (c k.succ.succ) := by rw [he]; exact ht
    have ht'' := cutRefitValue_middle μ j (n+2) c hs.monotone k.succ ht'
    rw [he] at ht''
    exact ht''

theorem near_cut_profile_first {μ κ : ℝ} (hμ : 0<μ) (j n : ℕ)
    (c : Fin (n+2) → ℝ) (hc : c ∈ orderedStripLists j (n+1))
    (hs : StrictMono c) (hwrap : c (Fin.last (n+1))<c 0+testPeriod j) (hκ : κ≤1/μ)
    (hnear : orderedStripCost μ j (n+1) c ≤ testReferenceCost hμ j+κ) :
    Nonempty (LocalCutProfile (cutRefitValue μ j (n+1) c) μ (c 0)) := by
  let a := c (Fin.last (n+1))
  let x := c 0
  let b := c (0 : Fin (n+1)).succ
  let T := testPeriod j
  let w := wrapRefit μ j a x
  let d := testTwist j
  let L := w.translate (-T) (-d)
  let R := middleRefit μ j x b
  have hb : x<b := hs (Fin.succ_pos _)
  obtain ⟨hj,hL,hR⟩ := near_reference_first_cut hμ j n c hc hs hwrap hκ hnear
  refine ⟨⟨a-T,b,L,R,?_,?_,?_,middleRefit_slope_bounds hμ hb j,?_,?_,hR⟩⟩
  · intro t ht
    rw [cutRefitValue_left μ j (n+1) c ht.2]
    simp [L,Piece.translate,sub_eq_add_neg]
    rfl
  · intro t ht
    have h := cutRefitValue_middle μ j (n+1) c hs.monotone (0 : Fin (n+1))
      (by simpa only [Fin.castSucc_zero] using ht)
    simpa only [Fin.castSucc_zero] using h
  · intro t ht
    have ht' : t+T ∈ Icc a (x+T) :=
      ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    simpa only [L,Piece.translate,sub_neg_eq_add] using wrapRefit_slope_bounds hμ j hwrap (t+T) ht'
  · change 1/μ ≤ |R.f x-L.f x|
    simpa only [L,Piece.translate,sub_neg_eq_add,← sub_eq_add_neg] using hj
  · change 1/(16*μ) ≤ x-(a-T)
    change 1/(16*μ) ≤ x+T-a at hL
    linarith only [hL]

theorem near_cut_profile_last {μ κ : ℝ} (hμ : 0<μ) (j n : ℕ)
    (c : Fin (n+2) → ℝ) (hc : c ∈ orderedStripLists j (n+1))
    (hs : StrictMono c) (hwrap : c (Fin.last (n+1))<c 0+testPeriod j) (hκ : κ≤1/μ)
    (hnear : orderedStripCost μ j (n+1) c ≤ testReferenceCost hμ j+κ) :
    Nonempty (LocalCutProfile (cutRefitValue μ j (n+1) c) μ (c (Fin.last (n+1)))) := by
  let a := c (Fin.last n).castSucc
  let x := c (Fin.last (n+1))
  let b := c 0+testPeriod j
  have ha : a<x := hs (Fin.castSucc_lt_last _)
  obtain ⟨hj,hL,hR⟩ := near_reference_last_cut hμ j n c hc hs hwrap hκ hnear
  refine ⟨⟨a,b,middleRefit μ j a x,wrapRefit μ j x (c 0),?_,?_,
    middleRefit_slope_bounds hμ ha j,wrapRefit_slope_bounds hμ j hwrap,hj,hL,hR⟩⟩
  · intro t ht
    have h := cutRefitValue_middle μ j (n+1) c hs.monotone (Fin.last n)
      (by simpa only [Fin.succ_last] using ht)
    simpa only [Fin.succ_last] using h
  · exact fun t ht => cutRefitValue_right μ j (n+1) c hs.monotone ht.1

theorem near_cut_profile_only {μ κ : ℝ} (hμ : 0<μ) (j : ℕ)
    (c : Fin 1 → ℝ) (hc : c ∈ orderedStripLists j 0) (hscale : 1≤μ*testPeriod j/2)
    (hκ : κ≤1/μ) (hnear : orderedStripCost μ j 0 c ≤ testReferenceCost hμ j+κ) :
    Nonempty (LocalCutProfile (cutRefitValue μ j 0 c) μ (c 0)) := by
  let x := c 0
  let T := testPeriod j
  let d := testTwist j
  let w := wrapRefit μ j x x
  let L := w.translate (-T) (-d)
  have hp : x < x+T := by
    have h := test_left_lt_right j
    dsimp [T,testPeriod]
    linarith only [h]
  obtain ⟨hj,hW⟩ := near_reference_only_cut hμ j c hc hscale hκ hnear
  refine ⟨⟨x-T,x+T,L,w,?_,?_,?_,wrapRefit_slope_bounds hμ j hp,?_,?_,?_⟩⟩
  · intro t ht
    rw [cutRefitValue_left μ j 0 c ht.2]
    simp [L,Piece.translate,Fin.last_zero,sub_eq_add_neg]
    rfl
  · intro t ht
    have h : c (Fin.last 0)<t := ht.1
    simpa only [Fin.last_zero] using cutRefitValue_right μ j 0 c (orderedStripLists.mono hc) h
  · intro t ht
    have ht' : t+T ∈ Icc x (x+T) :=
      ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    simpa only [L,Piece.translate,sub_neg_eq_add] using wrapRefit_slope_bounds hμ j hp (t+T) ht'
  · change 1/μ ≤ |w.f x-L.f x|
    simpa only [L,Piece.translate,sub_neg_eq_add,← sub_eq_add_neg] using hj
  · change 1/(16*μ) ≤ x-(x-T)
    linarith only [hW]
  · change 1/(16*μ) ≤ x+T-x
    linarith only [hW]

/-- Every actual cut of a distinct near-optimal profile has both bounded
slope pieces, the quantitative jump, and the two spacing margins. -/
theorem near_refitted_cut_profile {μ κ : ℝ} (hμ : 0<μ) (j n : ℕ)
    (c : Fin (n+1) → ℝ) (hc : c ∈ orderedStripLists j n)
    (hs : StrictMono c) (hwrap : c (Fin.last n)<c 0+testPeriod j)
    (hscale : 1≤μ*testPeriod j/2) (hκ : κ≤1/μ)
    (hnear : orderedStripCost μ j n c ≤ testReferenceCost hμ j+κ) (i : Fin (n+1)) :
    Nonempty (LocalCutProfile (cutRefitValue μ j n c) μ (c i)) := by
  cases n with
  | zero =>
    have he : i=0 := by apply Fin.ext; change i.val=0; have hi : i.val<1 := i.isLt; omega
    rw [he]
    exact near_cut_profile_only hμ j c hc hscale hκ hnear
  | succ n =>
    by_cases h0 : i=0
    · rw [h0]
      exact near_cut_profile_first hμ j n c hc hs hwrap hκ hnear
    by_cases ht : i=Fin.last (n+1)
    · rw [ht]
      exact near_cut_profile_last hμ j n c hc hs hwrap hκ hnear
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
      exact near_cut_profile_interior hμ j n c hc hs k hκ hnear

/-- Worth a full dyadic scale: the sole cut hypothesis in the paper is
automatic for the physical test interval and fidelity parameter. -/
theorem test_dyadic_half_period (j : ℕ) : 1≤fidelity (dyadicScale (j+1))*testPeriod j/2 := by
  rw [testPeriod_eq,radius_eq]
  let t := dyadicScale (j+1)
  have ht : 1≤t := by
    dsimp [t,dyadicScale]
    exact one_le_pow₀ (by norm_num)
  have hT : t≠0 := by linarith only [ht]
  change 1 ≤ fidelity t*(16*t⁻¹)/2
  have he : fidelity t*(16*t⁻¹)/2=8*t := by unfold fidelity; field_simp; ring
  rw [he]
  linarith only [ht]

/-- The geometric cuts of a refitted planar slice are exactly the cut
locations to which the two-piece result applies. -/
theorem AdmissiblePair.near_refitted_horizontal_cut (P : AdmissiblePair) {μ κ y x : ℝ}
    (hμ : 0<μ) (j : ℕ) (q : StripTrialChoice j) (hq : q.representsCuts (P.horizontalCuts j y))
    (hscale : 1≤μ*testPeriod j/2) (hκ : κ≤1/μ)
    (hnear : stripTrialCost μ j q ≤ testReferenceCost hμ j+κ) (hx : x ∈ P.horizontalCuts j y) :
    Nonempty (LocalCutProfile (stripTrialRefit μ j q) μ x) := by
  rcases q with _|⟨n,⟨c,hc⟩⟩
  · change P.horizontalCuts j y=∅ at hq
    rw [hq] at hx
    exact hx.elim
  change StrictMono c ∧ range c=P.horizontalCuts j y at hq
  have hInt (i : Fin (n+1)) : c i ∈ Ioo (testLeft j) (testRight j) := by
    have h : c i ∈ P.horizontalCuts j y := hq.2 ▸ mem_range_self i
    exact h.1
  have hw : c (Fin.last n)<c 0+testPeriod j := by
    linarith only [(hInt (Fin.last n)).2,(hInt 0).1,test_left_add_period j]
  rw [← hq.2] at hx
  obtain ⟨i,rfl⟩ := hx
  exact near_refitted_cut_profile hμ j n c hc hq.1 hw hscale hκ hnear i

theorem LocalCutProfile.left_trace_bound {u : ℝ → ℝ} {μ x : ℝ}
    (hμ : 0<μ) (P : LocalCutProfile u μ x) {t : ℝ} (ht : t ∈ Icc (x-1/(16*μ)) x) :
    |P.L.f t-P.L.f x| ≤ 2*|t-x| := by
  have hpos : 0≤1/(16*μ) := by positivity
  have hx : x ∈ Icc P.a x := ⟨by linarith only [hpos,P.leftSpace],le_rfl⟩
  have ht' : t ∈ Icc P.a x := ⟨by linarith only [ht.1,P.leftSpace],ht.2⟩
  simpa only [Real.norm_eq_abs] using
    (convex_Icc P.a x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (P.L.derivative z).hasDerivWithinAt)
      (fun z hz => by rw [Real.norm_of_nonneg (P.leftSlope z hz).1]; exact (P.leftSlope z hz).2) hx ht'

theorem LocalCutProfile.right_trace_bound {u : ℝ → ℝ} {μ x : ℝ}
    (hμ : 0<μ) (P : LocalCutProfile u μ x) {t : ℝ} (ht : t ∈ Icc x (x+1/(16*μ))) :
    |P.R.f t-P.R.f x| ≤ 2*|t-x| := by
  have hpos : 0≤1/(16*μ) := by positivity
  have hx : x ∈ Icc x P.b := ⟨le_rfl,by linarith only [hpos,P.rightSpace]⟩
  have ht' : t ∈ Icc x P.b := ⟨ht.1,by linarith only [ht.2,P.rightSpace]⟩
  simpa only [Real.norm_eq_abs] using
    (convex_Icc x P.b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (P.R.derivative z).hasDerivWithinAt)
      (fun z hz => by rw [Real.norm_of_nonneg (P.rightSlope z hz).1]; exact (P.rightSlope z hz).2) hx ht'

#print axioms test_dyadic_half_period
#print axioms AdmissiblePair.near_refitted_horizontal_cut
#print axioms LocalCutProfile.left_trace_bound
#print axioms LocalCutProfile.right_trace_bound
#print axioms near_refitted_cut_profile

end
end MumfordShah
