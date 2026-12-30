import NT.DynamicalSystems.BasinCrisis.MovingBarrierQuotient
import NT.DynamicalSystems.BasinCrisis.BasinBracketTopology

namespace BasinCrisis

open Set Function Filter
open scoped Topology
noncomputable section

theorem liftProjection_axis_representative (p : State) (hp : p.1=0) :
    ∃ θ : ℝ, liftProjection (0,θ,p.2.2)=p := by
  obtain ⟨θ,_,ht⟩ := AddCircle.eq_coe_Ico p.2.1
  refine ⟨θ,Prod.ext ?_ (Prod.ext ht rfl)⟩
  change (((0:ℝ):Circle))=p.1
  rw [AddCircle.coe_zero,hp]

theorem quotientPhysicalLift_axis_invariant
    {L : LiftState→LiftState} {degree : ℤ} (hL : ExactPhysicalDeck L degree)
    (hAxis : ∀ θ z, z∈Icc (-2:ℝ) 2 → (L (0,θ,z)).1=0)
    (p : State) (hp : p∈physicalWindow (-2) 2) (h0 : p.1=0) :
    (quotientPhysicalLift L p).1=0 := by
  obtain ⟨θ,he⟩ := liftProjection_axis_representative p h0
  rw [←he,← quotientPhysicalLift_semiconj hL]
  change (((L (0,θ,p.2.2)).1:ℝ):Circle)=0
  rw [hAxis θ p.2.2 hp,AddCircle.coe_zero]

/-- Once a point is below the centre threshold, uniform drift
to the low cutoff, followed by finite entry from below, brings
it into the closed low trap. -/
theorem quotient_axis_drop_enters_low
    {L : LiftState→LiftState} {degree : ℤ} (hL : ExactPhysicalDeck L degree)
    {r dOut c d : ℝ} (M : PostcriticalOuterMargins L r dOut) (hdOut : 0<dOut) (hd : 0<d)
    (hAxis : ∀ θ z, z∈Icc (-2:ℝ) 2 → (L (0,θ,z)).1=0)
    (hDrop : ∀ θ z : ℝ, z∈Icc lowTop c → z≤2 → (L (0,θ,z)).2.2≤z-d)
    (p : State) (hp : p∈physicalWindow (-2) 2) (hx : p.1=0) (hz : p.2.2≤c) :
    p∈Enters (quotientPhysicalLift L) lowBand := by
  let F := quotientPhysicalLift L
  have hLift := quotientPhysicalLift_semiconj hL
  obtain ⟨hIn,hBelow,_,hUp⟩ := postcritical_outer_margins_descend hLift M
  have hW (n : ℕ) : (F^[n]) p∈physicalWindow (-2) 2 := (hIn.iterate n) hp
  have hX (n : ℕ) : ((F^[n]) p).1=0 := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [iterate_succ_apply']
      exact quotientPhysicalLift_axis_invariant hL hAxis _ (hW n) ih
  have hBelowHit : ∃ n : ℕ, (F^[n]) p∈belowHeight lowTop := by
    by_contra! h
    let z (n : ℕ) := ((F^[n]) p).2.2
    have hzLow (n : ℕ) : lowTop≤z n := le_of_not_gt (h n)
    have hNeg (n : ℕ) (hn : z n≤c) : z (n+1)≤z n-d := by
      let q := (F^[n]) p
      obtain ⟨θ,e⟩ := liftProjection_axis_representative q (hX n)
      have hStep : z (n+1)=(F q).2.2 := by unfold z q; rw [iterate_succ_apply']
      rw [hStep]
      have he : (F q).2.2=(L (0,θ,q.2.2)).2.2 := by
        have h := congrArg (fun s : State => s.2.2) (hLift (0,θ,q.2.2))
        change (L (0,θ,q.2.2)).2.2=(F (liftProjection (0,θ,q.2.2))).2.2 at h
        rw [e] at h
        exact h.symm
      rw [he]
      exact hDrop θ (z n) ⟨hzLow n,hn⟩ (hW n).2
    have hStay (n : ℕ) : z n≤c := by
      induction n with
      | zero => exact hz
      | succ n ih => exact ((hNeg n ih).trans (sub_le_self _ hd.le)).trans ih
    obtain ⟨N,hN⟩ := sufficient_steps hd (2-lowTop)
    have hD := finite_drift (z:=z) d (N:=N) (fun n _ => hNeg n (hStay n))
    have ht : z 0≤2 := (hW 0).2
    linarith only [hD,hN,ht,hzLow N]
  obtain ⟨n,hn⟩ := hBelowHit
  obtain ⟨N,hN⟩ := lowBand_uniform_entry_from_below F hdOut hBelow hUp
  obtain ⟨j,_,hj⟩ := hN ((F^[n]) p) ⟨hW n,hn⟩
  exact ⟨j+n,by rwa [←iterate_add_apply] at hj⟩

theorem quotient_axis_outer_exit_enters_low
    {L : LiftState→LiftState} {degree : ℤ} (hL : ExactPhysicalDeck L degree)
    {r d : ℝ} (hr : 0<r) (M : PostcriticalOuterMargins L r d) (hd : 0<d)
    (hAxis : ∀ θ z, z∈Icc (-2:ℝ) 2 → (L (0,θ,z)).1=0)
    (p : State) (hp : p∈physicalWindow (-2) 2) (hx : p.1=0) (hz : p.2.2≤-r) :
    p∈Enters (quotientPhysicalLift L) lowBand := by
  refine quotient_axis_drop_enters_low hL M hd hd hAxis (fun θ z hzz ht => ?_) p hp hx hz
  have ha : r≤|z| := by
    rw [abs_of_nonpos (hzz.2.trans (neg_nonpos.mpr hr.le))]
    linarith only [hzz.2]
  exact M.centre_down θ z ⟨hzz.1,ht⟩ ha

/-- At criticality, any strictly negative centre point near the
circle descends to the low band. The near-axis quadratic bound
supplies a uniform step for the trajectory from that point; the
outer margin completes it beyond the fold strip. -/
theorem quotient_critical_below_axis_enters_low
    {L : LiftState→LiftState} {degree : ℤ} (hL : ExactPhysicalDeck L degree)
    {r d κ : ℝ} (_hr : 0<r) (M : PostcriticalOuterMargins L r d) (hd : 0<d) (hκ : 0<κ)
    (hAxis : ∀ θ z, z∈Icc (-2:ℝ) 2 → (L (0,θ,z)).1=0)
    (hInner : ∀ θ z : ℝ, z∈Icc lowTop 2 → |z|≤r → (L (0,θ,z)).2.2≤z-κ*z^2)
    (p : State) (hp : p∈physicalWindow (-2) 2) (hx : p.1=0) (hz : p.2.2<0) :
    p∈Enters (quotientPhysicalLift L) lowBand := by
  let D := min (κ*p.2.2^2) d
  have hD : 0<D := lt_min (mul_pos hκ (sq_pos_of_ne_zero hz.ne)) hd
  refine quotient_axis_drop_enters_low hL M hd hD hAxis (fun θ z hzz ht => ?_) p hp hx le_rfl
  by_cases hn : |z|≤r
  · have hq := hInner θ z ⟨hzz.1,ht⟩ hn
    have hh : p.2.2^2≤z^2 := by
      have h₁ : -p.2.2≤ -z := neg_le_neg hzz.2
      have h₂ : 0≤ -p.2.2 := neg_nonneg.mpr hz.le
      have := pow_le_pow_left₀ h₂ h₁ 2
      simpa only [neg_sq] using this
    exact hq.trans (sub_le_sub_left ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left hh hκ.le)) _)
  · exact (M.centre_down θ z ⟨hzz.1,ht⟩ (le_of_not_ge hn)).trans
      (sub_le_sub_left (min_le_right _ _) _)

def centreLiftStep (L : LiftState→LiftState) (p : ℝ×ℝ) : ℝ×ℝ :=
  (L (0,p.1,p.2)).2

theorem centreLiftStep_iterates_while_on_sheet {L : LiftState→LiftState}
    (hAxis : ∀ θ z, z∈Icc (-2:ℝ) 2 → (L (0,θ,z)).1=0)
    (p : ℝ×ℝ) (n : ℕ)
    (hStay : ∀ i<n, (((centreLiftStep L)^[i]) p).2∈Icc (-2:ℝ) 2) :
    (L^[n]) (0,p)=(0,((centreLiftStep L)^[n]) p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih (fun i hi => hStay i (hi.trans (Nat.lt_succ_self _))),iterate_succ_apply']
    exact Prod.ext (hAxis _ _ (hStay n (Nat.lt_succ_self _))) rfl

/-- The lower and upper point of the precritical square-root
bracket enter the two actual trapping basins. The centre map
need only coincide with the full map before each first crossing. -/
theorem precritical_centre_brackets_enter_both_bands
    {L : LiftState→LiftState} {degree : ℤ} (hL : ExactPhysicalDeck L degree)
    {r d c C m M' dOut : ℝ} (hr : 0<r) (hr₁ : r≤1) (hOut : PostcriticalOuterMargins L r dOut)
    (hdOut : 0<dOut) (hAxis : ∀ θ z, z∈Icc (-2:ℝ) 2 → (L (0,θ,z)).1=0)
    {l : ℝ→ℝ} (hl : Periodic l 1)
    (hBracket : PrecriticalCenterBrackets (centreLiftStep L) r d c C m M')
    (hB : Real.sqrt (4*M'/c)*Real.sqrt d≤highTop) :
    let A := Real.sqrt (m/C)*Real.sqrt d
    let B := Real.sqrt (4*M'/c)*Real.sqrt d
    let F := quotientPhysicalLift L
    ∀ θ : ℝ, liftProjection (0,θ,-A)∈Enters F (movingUpperBand l) ∧
      liftProjection (0,θ,-B)∈Enters F lowBand := by
  dsimp only
  intro θ
  let F := quotientPhysicalLift L
  let A := Real.sqrt (m/C)*Real.sqrt d
  let B := Real.sqrt (4*M'/c)*Real.sqrt d
  let T := centreLiftStep L
  have hSemi : Semiconj liftProjection L F := quotientPhysicalLift_semiconj hL
  obtain ⟨hW,_,_,_⟩ := postcritical_outer_margins_descend hSemi hOut
  obtain ⟨⟨hA,hAB,hBr⟩,_,hUp,hDown⟩ := hBracket
  have hr₂ : r≤2 := hr₁.trans (by norm_num)
  constructor
  · obtain ⟨n,hPrior,hExit⟩ := hUp θ
    have hPrior' (i : ℕ) (hi : i<n+1) : ((T^[i]) (θ,-A)).2∈Icc (-2:ℝ) 2 := by
      have hh := hPrior i (Nat.le_of_lt_succ hi)
      exact ⟨(by linarith [hAB,hBr,hr₂] : (-2:ℝ)≤-A).trans hh.1,
        hh.2.le.trans (by norm_num)⟩
    have h := centreLiftStep_iterates_while_on_sheet hAxis (θ,-A) (n+1) hPrior'
    have e := hSemi.iterate_right (n+1) (0,θ,-A)
    rw [h] at e
    refine ⟨n+1,?_⟩
    rw [← e]
    change movingBarrierShiftQuotient l (liftProjection (0, (T^[n+1] (θ,-A)).1,
      (T^[n+1] (θ,-A)).2))∈upperBand
    change movingBarrierShiftQuotient l (0, ((T^[n+1] (θ,-A)).1:Circle),
      (T^[n+1] (θ,-A)).2)∈upperBand
    rw [movingBarrierShift_axis hl]
    exact ⟨hExit.1,hExit.2.trans hB⟩
  · obtain ⟨n,hPrior,hExit⟩ := hDown θ
    have hPrior' (i : ℕ) (hi : i<n+1) : ((T^[i]) (θ,-B)).2∈Icc (-2:ℝ) 2 := by
      have hh := hPrior i (Nat.le_of_lt_succ hi)
      exact ⟨(neg_le_neg hr₂).trans hh.1.le,hh.2.trans (by linarith)⟩
    have h := centreLiftStep_iterates_while_on_sheet hAxis (θ,-B) (n+1) hPrior'
    have e := hSemi.iterate_right (n+1) (0,θ,-B)
    rw [h] at e
    let q := (F^[n+1]) (liftProjection (0,θ,-B))
    have hp : liftProjection (0,θ,-B)∈physicalWindow (-2) 2 := by
      change -B∈Icc (-2:ℝ) 2
      exact ⟨by linarith [hBr,hr₂],by linarith [hA,hAB]⟩
    have hq : q∈physicalWindow (-2) 2 := (hW.iterate (n+1)) hp
    have hqₓ : q.1=0 := by
      change ((F^[n+1]) (liftProjection (0,θ,-B))).1=0
      rw [←e]
      change (((0:ℝ):Circle))=0
      rw [AddCircle.coe_zero]
    have hqz : q.2.2≤-r := by
      change ((F^[n+1]) (liftProjection (0,θ,-B))).2.2≤-r
      rw [←e]
      exact hExit
    obtain ⟨j,hj⟩ := quotient_axis_outer_exit_enters_low hL hr hOut hdOut hAxis q hq hqₓ hqz
    exact ⟨j+(n+1),by rw [iterate_add_apply]; exact hj⟩

#print axioms quotient_axis_outer_exit_enters_low
#print axioms quotient_critical_below_axis_enters_low
#print axioms precritical_centre_brackets_enter_both_bands

end
end BasinCrisis
