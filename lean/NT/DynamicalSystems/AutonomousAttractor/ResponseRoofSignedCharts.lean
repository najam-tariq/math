import NT.DynamicalSystems.AutonomousAttractor.ResponseRoofTimeRates

namespace AutonomousStrange

open Function Filter Set
open scoped Topology
noncomputable section

namespace RoofClock
variable {X : Type*} [MeasurableSpace X]

/-- Height translations on the ambient space compose before choosing
a fundamental-strip representative. -/
theorem branch_add_time (C : RoofClock X) (r t : ℝ) (n m : ℤ) (x : X×ℝ) :
    C.branch t m (C.branch r n x)=C.branch (r+t) (n+m) x := by
  apply Prod.ext
  · exact (C.iterate_add n m x.1).symm
  · simp only [branch,height_add]
    ring

/-- Every signed branch represents the same point after normalization
to the roof strip. This does not require the endpoint to avoid a seam. -/
theorem normalize_branch (C : RoofClock X) (r : ℝ) (n : ℤ) (x : X×ℝ) :
    C.move 0 (C.branch r n x) = C.move r x := by
  let y := C.branch r n x
  let m := C.indexAt y.1 y.2
  have hm := C.indexAt_spec y.1 y.2
  have hl : C.height x.1 (n+m) ≤ x.2+r := by
    rw [height_add]
    change C.height x.1 n+C.height y.1 m≤_
    have h := hm.1
    change C.height y.1 m ≤ x.2+r-C.height x.1 n at h
    linarith only [h]
  have hr : x.2+r<C.height x.1 (n+m+1) := by
    rw [add_assoc,height_add]
    change _<C.height x.1 n+C.height y.1 (m+1)
    have h := hm.2
    change x.2+r-C.height x.1 n<C.height y.1 (m+1) at h
    linarith only [h]
  have hk := C.indexAt_eq x.1 (x.2+r) (n+m) hl hr
  change C.branch 0 (C.indexAt y.1 (y.2+0)) y =
    C.branch r (C.indexAt x.1 (x.2+r)) x
  rw [add_zero,hk]
  change C.branch 0 m (C.branch r n x)=_
  rw [branch_add_time,add_zero]

theorem branch_zero_zero (C : RoofClock X) (x : X×ℝ) : C.branch 0 0 x=x := by
  cases x
  simp [branch]

/-- Two representatives of the same roof point differ by an integral
section return and its signed return height. -/
theorem same_normalization_is_branch (C : RoofClock X) (x y : X×ℝ)
    (h : C.move 0 x=C.move 0 y) : ∃ n : ℤ, C.branch 0 n x=y := by
  let a := C.indexAt x.1 x.2
  let b := C.indexAt y.1 y.2
  refine ⟨a + -b,?_⟩
  have he : C.branch 0 a x=C.branch 0 b y := by
    simpa only [move,add_zero,a,b] using h
  have hh := congrArg (C.branch 0 (-b)) he
  rw [branch_add_time,branch_add_time,add_zero,add_neg_cancel,branch_zero_zero] at hh
  exact hh

/-- Normalization is injective when the two heights lie in a window smaller
than the uniform lower roof bound, even across a return seam. -/
theorem normalize_injective_near_height (C : RoofClock X) (x y : X×ℝ)
    (hGap : |x.2-y.2| < C.lower) (h : C.move 0 x=C.move 0 y) : x=y := by
  obtain ⟨n,hn⟩ := C.same_normalization_is_branch x y h
  have hx : C.height x.1 n=x.2-y.2 := by
    have hy := congrArg Prod.snd hn
    change x.2+0-C.height x.1 n=y.2 at hy
    linarith only [hy]
  have hab := abs_lt.mp hGap
  have nz : n=0 := by
    rcases lt_trichotomy n 0 with hneg|hzero|hpos
    · exfalso
      have hc : (n:ℝ)≤-1 := by exact_mod_cast (show n≤(-1:ℤ) by omega)
      have hbound := C.height_le_linear x.1 hneg.le
      have hmul := mul_le_mul_of_nonneg_right hc C.lower_pos.le
      linarith only [hx,hab.1,hbound,hmul]
    · exact hzero
    · exfalso
      have hc : (1:ℝ)≤n := by exact_mod_cast (show (1:ℤ)≤n by omega)
      have hbound := C.linear_le_height x.1 hpos.le
      have hmul := mul_le_mul_of_nonneg_right hc C.lower_pos.le
      linarith only [hx,hab.2,hbound,hmul]
  rwa [nz,branch_zero_zero] at hn

end RoofClock

namespace BaseProjective

open ResponseTriangular

theorem real_eq_of_circle_eq_of_near {x y : ℝ} (he : (x:UnitAddCircle)=(y:UnitAddCircle))
    (hd : dist x y < 1) : x=y := by
  have h0 : ((x-y:ℝ):UnitAddCircle)=0 := by rw [AddCircle.coe_sub,he,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mp h0
  have hr : (k:ℝ)=x-y := by simpa only [zsmul_eq_mul,mul_one] using hk
  have hk₁ : |k| < 1 := by
    rw [Real.dist_eq,← hr] at hd
    exact_mod_cast hd
  have hk₀ : k=0 := by have h := abs_lt.mp hk₁; omega
  rw [hk₀,Int.cast_zero] at hr
  exact sub_eq_zero.mp hr.symm

theorem reduceClock_injective_of_near {x y : VT} (hd : dist x y < 1)
    (he : reduceClock x=reduceClock y) : x=y := by
  have hV : dist x.1 y.1 ≤ dist x y := le_max_left _ _
  have hP : dist x.1.1 y.1.1 ≤ dist x.1 y.1 := le_max_left _ _
  have hF : dist x.1.2 y.1.2 ≤ dist x.1 y.1 := le_max_right _ _
  have hθ : dist x.1.1.1 y.1.1.1 ≤ dist x.1.1 y.1.1 := le_max_left _ _
  have hφ : dist x.1.1.2 y.1.1.2 ≤ dist x.1.1 y.1.1 := le_max_right _ _
  have hx : dist x.1.2.1 y.1.2.1 ≤ dist x.1.2 y.1.2 := le_max_left _ _
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · exact real_eq_of_circle_eq_of_near
          (congrArg (fun z : SectionState×ℝ => z.1.1.1) he) (hθ.trans (hP.trans hV) |>.trans_lt hd)
      · exact real_eq_of_circle_eq_of_near
          (congrArg (fun z : SectionState×ℝ => z.1.1.2) he) (hφ.trans (hP.trans hV) |>.trans_lt hd)
    · apply Prod.ext
      · exact real_eq_of_circle_eq_of_near
          (congrArg (fun z : SectionState×ℝ => z.1.2.1) he) (hx.trans (hF.trans hV) |>.trans_lt hd)
      · exact congrArg (fun z : SectionState×ℝ => z.1.2.2) he
  · exact congrArg (fun z : SectionState×ℝ => z.2) he

section Clock
variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) (hRoof : ∀ x, cosineRoof Q c x ∈ Icc (1/2:ℝ) (3/2))

local notation "C" => responseRoofClock p β i hQ c hRoof

/-- Use signed height coordinates and normalize only when reading the
fundamental-strip representative. -/
def readSignedClock (v : VT) : SectionState×ℝ := (C).move 0 (reduceClock v)

/-- Signed real coordinates are locally injective at every point, including
those whose normalized representative is on the seam. -/
theorem readSignedClock_injOn_ball (z : VT) :
    InjOn (readSignedClock p β i hQ c hRoof) (Metric.ball z (1/4)) := by
  intro x hx y hy he
  have hxy : dist x y < 1/2 := by
    have hx' := Metric.mem_ball.mp hx
    have hy' := Metric.mem_ball.mp hy
    rw [dist_comm y z] at hy'
    have ht := (dist_triangle x z y).trans_lt (add_lt_add hx' hy')
    rwa [show (1/4:ℝ)+1/4=1/2 by norm_num] at ht
  have hGap : |(reduceClock x).2-(reduceClock y).2| < (C).lower := by
    change |x.2-y.2| < (1/2:ℝ)
    rw [← Real.dist_eq]
    exact (show dist x.2 y.2≤dist x y from le_max_right _ _).trans_lt hxy
  exact reduceClock_injective_of_near (hxy.trans (by norm_num))
    ((C).normalize_injective_near_height _ _ hGap he)

/-- The actual suspension time map has the stated differentiable signed
lift, including when its endpoint crosses the strip seam. This identifies
the normalization map, not a smooth structure on the autonomous manifold. -/
theorem responseClock_signed_time_deriv (q : V) (s t : ℝ) (n : ℕ) :
    ∃ L : VT→VT, HasFDerivAt L (returnClockDeriv p β i Q c q n) (q,s) ∧
      ∀ᶠ v : VT in 𝓝 (q,s), (C).move t (readSignedClock p β i hQ c hRoof v) =
        readSignedClock p β i hQ c hRoof (L v) := by
  refine ⟨fixedClockLift p β i Q c q n t,fixedClockLift_deriv p β i hQ c q n t s,?_⟩
  filter_upwards [responseClock_branch_lift p β i hQ c hRoof q n t s] with v hv
  change (C).move t ((C).move 0 (reduceClock v)) = (C).move 0 (reduceClock _)
  rw [← RoofClock.move_add,zero_add,← hv,RoofClock.normalize_branch]

/-- At the branch selected by the actual clock, the elapsed-time derivative
certificate is represented by a signed lift valid even at return seams. -/
theorem responseClock_selected_signed_time_deriv (q : V) (s t : ℝ) :
    ∃ L : VT→VT,
      HasFDerivAt L (returnClockDeriv p β i Q c q (timeReturnCount p β i hQ c hRoof q s t)) (q,s) ∧
      ∀ᶠ v : VT in 𝓝 (q,s), (C).move t (readSignedClock p β i hQ c hRoof v) =
        readSignedClock p β i hQ c hRoof (L v) :=
  responseClock_signed_time_deriv p β i hQ c hRoof q s t _

/-- Under the fiber rate assumption, the actual roof time maps have locally
injective signed-coordinate lifts whose derivative has zero elapsed-time
logarithmic growth, with no exceptional seam times. -/
theorem responseClock_signed_rate_zero (q : V) (s : ℝ) {rate : ℝ} (hRate : rate≤0)
    (hFiber : Tendsto (fun n : ℕ =>
      Real.log (fiberJacobian p (q.1.1:UnitAddCircle) n q.2.1)/(n:ℝ)) atTop (𝓝 rate)) :
    ∃ L : ℝ→VT→VT,
      (∀ t, ∀ᶠ v : VT in 𝓝 (q,s), (C).move t (readSignedClock p β i hQ c hRoof v) =
        readSignedClock p β i hQ c hRoof (L t v)) ∧
      Tendsto (fun t : ℝ => Real.log ‖fderiv ℝ (L t) (q,s)‖/t) atTop (𝓝 0) := by
  choose L hD hRep using (fun t => responseClock_selected_signed_time_deriv p β i hQ c hRoof q s t)
  refine ⟨L,hRep,?_⟩
  exact (responseClock_branch_physical_rate_zero p β i hQ c hRoof q s hRate hFiber).congr
    (fun t => by rw [(hD t).fderiv])

end Clock
end BaseProjective

#print axioms RoofClock.normalize_branch
#print axioms RoofClock.normalize_injective_near_height
#print axioms BaseProjective.readSignedClock_injOn_ball
#print axioms BaseProjective.responseClock_signed_time_deriv
#print axioms BaseProjective.responseClock_selected_signed_time_deriv
#print axioms BaseProjective.responseClock_signed_rate_zero

end
end AutonomousStrange
