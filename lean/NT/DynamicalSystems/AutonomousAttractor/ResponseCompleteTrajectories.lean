import NT.DynamicalSystems.AutonomousAttractor.ResponseLiftedReturnClock

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

open ResponseTriangular

def shiftPhase (m : ℤ) (z : ℝ×V) : ℝ×V := z+((m:ℝ),0)

theorem periodicPassageVector_shiftPhase (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) (m : ℤ) (z : ℝ×V) :
    periodicPassageVector p β i Q c (shiftPhase m z)=periodicPassageVector p β i Q c z := by
  change periodicPassageVector p β i Q c (z.1+(m:ℝ),z.2+0)=_
  rw [add_zero]
  exact periodicPassageVector_phase p β i Q c z.1 z.2 m

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹)

local notation "C" => liftedReturnClock p β i hQ c hB hR

/-- Choose the correct passage by the signed roof index, then add its
integer phase to the passage solution on the real cover. -/
def concatenatePassages (x : V) (a : ℝ) (m : ℤ) (t : ℝ) : ℝ×V :=
  let n := (C).indexAt x (a+t)
  shiftPhase (m+n) (passageSolution p β i Q c hB hPulse hR
    ((C).iterate n x) (a+t-(C).height x n))

theorem concatenatePassages_at_index (x : V) (a : ℝ) (m : ℤ) {t : ℝ} {n : ℤ}
    (hn : (C).indexAt x (a+t)=n) :
    concatenatePassages p β i hQ c hB hPulse hR x a m t =
      shiftPhase (m+n) (passageSolution p β i Q c hB hPulse hR
        ((C).iterate n x) (a+t-(C).height x n)) := by
  simp only [concatenatePassages,hn]

theorem liftedReturnClock_iterate_succ (x : V) (n : ℤ) :
    (C).iterate (n+1) x=liftedSectionReturn p β i ((C).iterate n x) := by
  rw [RoofClock.iterate_add]
  simp [RoofClock.iterate,liftedReturnClock]

/-- On a two-sided neighborhood of a crossing, the same vertical formula
holds across both branches. It uses the left and right collars and the
exact real section return before shifting the integer phase. -/
theorem concatenatePassages_at_seam (x : V) (a : ℝ) (m : ℤ) (t : ℝ) (n : ℤ)
    (hEq : (C).height x n=a+t) :
    ∀ᶠ r : ℝ in 𝓝 t, concatenatePassages p β i hQ c hB hPulse hR x a m r =
      (r-t+((m+n:ℤ):ℝ),(C).iterate n x) := by
  have hNear : ∀ᶠ r : ℝ in 𝓝 t, r∈Ioo (t-1/4) (t+1/4) :=
    isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩
  filter_upwards [hNear] with r hr
  by_cases h : t≤r
  · have hNext := (C).height_succ x n
    have hLower : (1/2:ℝ)≤(C).roof ((C).iterate n x) := (C).lower_le _
    have hi := (C).indexAt_eq x (a+r) n (by linarith only [h,hEq])
      (by linarith only [hr.2,hNext,hLower,hEq])
    rw [concatenatePassages_at_index p β i hQ c hB hPulse hR x a m hi,
      show a+r-(C).height x n=r-t by linarith only [hEq]]
    rw [passageSolution_left_elapsed p β i Q c hB hPulse hR _
      (by linarith only [hr.2])]
    simp [shiftPhase]
  · let k := n-1
    have hk : k+1=n := by dsimp [k]; omega
    let y := (C).iterate k x
    have hPrev : (C).height x n=(C).height x k+(C).roof y := by
      rw [← hk,RoofClock.height_succ]
    have hLower : (1/2:ℝ)≤(C).roof y := (C).lower_le _
    have hi : (C).indexAt x (a+r)=k := (C).indexAt_eq x (a+r) k
      (by linarith only [hr.1,hPrev,hLower,hEq]) (by rw [hk]; linarith only [lt_of_not_ge h,hEq])
    have hRPrev : a+r-(C).height x k=cosineRoof Q c y.1.2+(r-t) := by
      change (C).height x n=(C).height x k+cosineRoof Q c y.1.2 at hPrev
      linarith only [hEq,hPrev]
    have hX : liftedSectionReturn p β i y=(C).iterate n x := by
      rw [← hk,liftedReturnClock_iterate_succ]
    rw [concatenatePassages_at_index p β i hQ c hB hPulse hR x a m hi,hRPrev,
      passageSolution_right_elapsed p β i Q c hB hPulse hR y (by linarith only [hr.1]),hX]
    apply Prod.ext
    · change 1+(r-t)+((m+k:ℤ):ℝ)=r-t+((m+n:ℤ):ℝ)
      rw [Int.cast_add,Int.cast_add,← hk,Int.cast_add,Int.cast_one]
      ring
    · simp [shiftPhase]

/-- Concatenation solves the global smooth periodic real field at every
real time. The proof covers interior times and seam times separately. -/
theorem concatenatePassages_hasDerivAt (x : V) (a : ℝ) (m : ℤ) (t : ℝ) :
    HasDerivAt (concatenatePassages p β i hQ c hB hPulse hR x a m)
      (periodicPassageVector p β i Q c (concatenatePassages p β i hQ c hB hPulse hR x a m t)) t := by
  let n := (C).indexAt x (a+t)
  let v := (C).iterate n x
  let b := a+t-(C).height x n
  have hIndex : (C).indexAt x (a+t)=n := rfl
  have ⟨hl,hu⟩ := (C).indexAt_spec x (a+t)
  change (C).height x n≤a+t at hl
  change a+t<(C).height x (n+1) at hu
  by_cases hIn : (C).height x n<a+t
  · have hRoof : b∈Icc 0 (cosineRoof Q c v.1.2) := by
      rw [RoofClock.height_succ] at hu
      change a+t < (C).height x n+cosineRoof Q c v.1.2 at hu
      unfold b
      exact ⟨by linarith only [hl],by linarith only [hu]⟩
    let g (r : ℝ) := shiftPhase (m+n) (passageSolution p β i Q c hB hPulse hR v
      (a+r-(C).height x n))
    have hBand : Ioo ((C).height x n-a) ((C).height x (n+1)-a) ∈ 𝓝 t :=
      isOpen_Ioo.mem_nhds ⟨by linarith only [hIn],by linarith only [hu]⟩
    have hE : concatenatePassages p β i hQ c hB hPulse hR x a m =ᶠ[𝓝 t] g := by
      filter_upwards [hBand] with r hr
      exact concatenatePassages_at_index p β i hQ c hB hPulse hR x a m
        ((C).indexAt_eq x (a+r) n (by linarith only [hr.1]) (by linarith only [hr.2]))
    have hAff : HasDerivAt (fun r : ℝ => a+r-(C).height x n) 1 t :=
      ((hasDerivAt_id t).const_add a).sub_const _
    have hD := ((passageSolution_deriv_periodic p β i Q c hB hPulse hR v b hRoof).scomp t hAff).add_const
      ((((m+n:ℤ):ℝ)),(0:V))
    have hG : HasDerivAt g (periodicPassageVector p β i Q c (g t)) t := by
      rw [show periodicPassageVector p β i Q c (g t)=periodicPassageVector p β i Q c
        (passageSolution p β i Q c hB hPulse hR v b) from periodicPassageVector_shiftPhase p β i Q c (m+n) _]
      simpa only [one_smul] using hD
    rw [hE.self_of_nhds]
    exact hG.congr_of_eventuallyEq hE
  · have he : (C).height x n=a+t := le_antisymm hl (le_of_not_gt hIn)
    have hE := concatenatePassages_at_seam p β i hQ c hB hPulse hR x a m t n he
    have hv : periodicPassageVector p β i Q c
        (concatenatePassages p β i hQ c hB hPulse hR x a m t)=((1:ℝ),0) := by
      rw [hE.self_of_nhds,sub_self,zero_add]
      exact periodicPassageVector_near_int p β i Q c _ (m+n) (by simp) (by simp)
    rw [hv]
    have h : HasDerivAt (fun r : ℝ => (r-t+((m+n:ℤ):ℝ),v)) ((1:ℝ),0) t :=
      (((hasDerivAt_id t).sub_const t).add_const _).prodMk (hasDerivAt_const t v)
    exact h.congr_of_eventuallyEq hE

#print axioms concatenatePassages_at_seam
#print axioms concatenatePassages_hasDerivAt

end
end AutonomousStrange.BaseProjective
