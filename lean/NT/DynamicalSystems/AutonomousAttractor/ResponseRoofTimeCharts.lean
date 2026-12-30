import NT.DynamicalSystems.AutonomousAttractor.ResponseRoofClock

namespace AutonomousStrange.BaseProjective

open Filter Function Set
open scoped Topology
noncomputable section

open ResponseTriangular

def reduceClock (z : VT) : SectionState×ℝ := (reduceSection z.1,z.2)

/-- The real-coordinate expression for the n-th fixed-time branch. -/
def fixedClockLift (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) (q : V) (n : ℕ) (r : ℝ) (z : VT) : VT :=
  (sectionIterLift p β i q n z.1,z.2+r-roofSum Q β c n z.1.1.2)

theorem fixedClockLift_deriv (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) (q : V) (n : ℕ) (r s : ℝ) :
    HasFDerivAt (fixedClockLift p β i Q c q n r) (returnClockDeriv p β i Q c q n) (q,s) := by
  have he : fixedClockLift p β i Q c q n r =
      (fun v => returnClockLift p β i Q c q n v+((0:V),r-roofSum Q β c n q.1.2)) := by
    funext v
    apply Prod.ext
    · change _ = sectionIterLift p β i q n v.1+0
      rw [add_zero]
      rfl
    · change v.2+r-roofSum Q β c n v.1.1.2 =
        v.2-roofSum Q β c n v.1.1.2+roofSum Q β c n q.1.2+(r-roofSum Q β c n q.1.2)
      ring
  rw [he]
  exact (returnClockLift_deriv p β i hQ c q n s).add_const _

section Clock
variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) (hRoof : ∀ x, cosineRoof Q c x ∈ Icc (1/2:ℝ) (3/2))

local notation "C" => responseRoofClock p β i hQ c hRoof

theorem responseClock_branch_lift (q : V) (n : ℕ) (r s : ℝ) :
    ∀ᶠ v : VT in 𝓝 (q,s), (C).branch r (n:ℤ) (reduceClock v) =
      reduceClock (fixedClockLift p β i Q c q n r v) := by
  have hpr : Tendsto (fun v : VT => v.1) (𝓝 (q,s)) (𝓝 q) := continuous_fst.continuousAt
  filter_upwards [hpr.eventually (sectionIterLift_represents p β i q n)] with v hv
  apply Prod.ext
  · change (C).iterate (n:ℤ) (reduceSection v.1) = reduceSection (sectionIterLift p β i q n v.1)
    rw [responseClock_iterate_nat]
    exact hv.symm
  · change v.2+r-(C).height (reduceSection v.1) (n:ℤ) = v.2+r-roofSum Q β c n v.1.1.2
    rw [responseClock_height_nat]

/-- When the output height is strictly inside a roof band, the branch index
is constant near the starting point. This identifies the chart with the
actual suspension time map, rather than only with a formal shear. -/
theorem responseClock_move_lift_interior (q : V) (n : ℕ) (r s : ℝ)
    (hLo : (C).height (reduceSection q) (n:ℤ)<s+r)
    (hHi : s+r<(C).height (reduceSection q) ((n:ℤ)+1)) :
    ∀ᶠ v : VT in 𝓝 (q,s), (C).move r (reduceClock v) =
      reduceClock (fixedClockLift p β i Q c q n r v) := by
  have ht : Continuous (fun v : VT => v.2+r) := continuous_snd.add continuous_const
  have hn (m : ℕ) : Continuous (fun v : VT => (C).height (reduceSection v.1) (m:ℤ)) :=
    continuous_responseClock_height p β i hQ c hRoof m
  have hL : ∀ᶠ v : VT in 𝓝 (q,s), (C).height (reduceSection v.1) (n:ℤ)<v.2+r :=
    (hn n).continuousAt.eventually_lt ht.continuousAt hLo
  have hH : ∀ᶠ v : VT in 𝓝 (q,s), v.2+r<(C).height (reduceSection v.1) ((n:ℤ)+1) := by
    simp only [← Nat.cast_succ] at hHi ⊢
    exact ht.continuousAt.eventually_lt (hn (n+1)).continuousAt hHi
  filter_upwards [hL,hH,responseClock_branch_lift p β i hQ c hRoof q n r s] with v hl hh hBranch
  have hi := (C).indexAt_eq (reduceSection v.1) (v.2+r) (n:ℤ) hl.le hh
  change (C).branch r ((C).indexAt (reduceSection v.1) (v.2+r)) (reduceClock v) = _
  rwa [hi]

/-- The interior lift gives the derivative of the actual time map on the
fundamental strip whenever the input and output are both interior. -/
theorem responseClock_move_deriv_interior (q : V) (n : ℕ) (r s : ℝ)
    (hs : 0<s) (hsR : s<(C).roof (reduceSection q))
    (hLo : (C).height (reduceSection q) (n:ℤ)<s+r)
    (hHi : s+r<(C).height (reduceSection q) ((n:ℤ)+1)) :
    ∃ L : VT→VT, HasFDerivAt L (returnClockDeriv p β i Q c q n) (q,s) ∧
      ∀ᶠ v : VT in 𝓝 (q,s), InRoof (C).roof (reduceClock v) ∧
        (C).move r (reduceClock v) = reduceClock (L v) := by
  refine ⟨fixedClockLift p β i Q c q n r,fixedClockLift_deriv p β i hQ c q n r s,?_⟩
  have hR : Continuous (fun v : VT => (C).roof (reduceSection v.1)) := by
    change Continuous (fun v : VT => circleRoof Q c (v.1.1.2:UnitAddCircle))
    simp only [circleRoof_coe]
    exact (cosineRoof_smooth hQ c).continuous.comp continuous_fst.fst.snd
  have hp : ∀ᶠ v : VT in 𝓝 (q,s), 0<v.2 :=
    continuous_snd.continuousAt.eventually (lt_mem_nhds hs)
  have hr : ∀ᶠ v : VT in 𝓝 (q,s), v.2<(C).roof (reduceSection v.1) :=
    continuous_snd.continuousAt.eventually_lt hR.continuousAt hsR
  filter_upwards [hp,hr,responseClock_move_lift_interior p β i hQ c hRoof q n r s hLo hHi]
    with v hv₀ hvR hM
  exact ⟨⟨hv₀.le,hvR⟩,hM⟩

end Clock

#print axioms fixedClockLift_deriv
#print axioms responseClock_branch_lift
#print axioms responseClock_move_lift_interior
#print axioms responseClock_move_deriv_interior

end
end AutonomousStrange.BaseProjective
