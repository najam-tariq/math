import NT.DynamicalSystems.AutonomousAttractor.ClockRoofRegularity
import NT.DynamicalSystems.AutonomousAttractor.ClockCocycle

namespace AutonomousStrange

open Filter Set Function
open scoped Topology BigOperators
noncomputable section

theorem periodic_deriv_one {f : ℝ→ℝ} (hp : Periodic f 1) (hd : Differentiable ℝ f) :
    Periodic (deriv f) 1 := by
  intro x
  have h := ((hd (x+1)).hasDerivAt).comp x ((hasDerivAt_id x).add_const 1)
  have he : (fun y => f (y+1))=f := funext hp
  have hh : HasDerivAt (fun y => f (y+1)) (deriv f (x+1)) x := by
    simpa only [Function.comp_def,mul_one] using h
  rw [he] at hh
  exact hh.deriv.symm

/-- A smooth periodic real roof has a global derivative bound, since
its derivative is periodic and bounded on a fundamental interval. -/
theorem cosineRoof_deriv_bounded {q : ℕ→ℕ} (hq : StrictMono q) (c : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x, |deriv (cosineRoof q c) x|≤C := by
  have hS := cosineRoof_smooth hq c
  have hD := hS.differentiable (by simp)
  have hC := hS.continuous_deriv (by simp)
  have hP := periodic_deriv_one (cosineRoof_periodic q c) hD
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image
    hC.abs.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun x => ?_⟩
  have hFx : Int.fract x ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩
  have hEq : deriv (cosineRoof q c) (Int.fract x)=deriv (cosineRoof q c) x := by
    simpa only [Int.fract,mul_one] using hP.sub_int_mul_eq (x := x) ⌊x⌋
  exact (hB ⟨Int.fract x,hFx,congrArg abs hEq⟩).trans (le_max_left _ _)

/-- The return-time sum has derivative equal to the sum of the translated
roof derivatives. The rotation phases have derivative one. -/
theorem roofSum_hasDerivAt {q : ℕ→ℕ} (hq : StrictMono q) (β c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (roofSum q β c n)
      (∑ j ∈ Finset.range n, deriv (cosineRoof q c) (x+(j:ℝ)*β)) x := by
  have hd := (cosineRoof_smooth hq c).differentiable (by simp)
  apply HasDerivAt.fun_sum
  intro j _
  have h := ((hd (x+(j:ℝ)*β)).hasDerivAt).comp x ((hasDerivAt_id x).add_const ((j:ℝ)*β))
  simpa only [Function.comp_def,mul_one] using h

theorem roofSum_deriv_linear {q : ℕ→ℕ} (hq : StrictMono q) (c : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (β x : ℝ) (n : ℕ), |deriv (roofSum q β c n) x|≤C*(n:ℝ) := by
  obtain ⟨C,hC,h⟩ := cosineRoof_deriv_bounded hq c
  refine ⟨C,hC,fun β x n => ?_⟩
  rw [(roofSum_hasDerivAt hq β c n x).deriv]
  calc
    _ ≤ ∑ j ∈ Finset.range n, |deriv (cosineRoof q c) (x+(j:ℝ)*β)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range n, C := Finset.sum_le_sum (fun _ _ => h _)
    _ = C*(n:ℝ) := by simp [mul_comm]

theorem roofSum_time_bounds {q : ℕ→ℕ} {c : ℝ}
    (hR : ∀ x, cosineRoof q c x ∈ Icc (1/2:ℝ) (3/2)) (β x : ℝ) (n : ℕ) :
    (n:ℝ)/2≤roofSum q β c n x ∧ roofSum q β c n x≤3*(n:ℝ)/2 := by
  unfold roofSum
  constructor
  · calc
      _ = ∑ _j ∈ Finset.range n, (1/2:ℝ) := by simp [div_eq_mul_inv]
      _ ≤ _ := Finset.sum_le_sum fun _ _ => (hR _).1
  · calc
      _ ≤ ∑ _j ∈ Finset.range n, (3/2:ℝ) := Finset.sum_le_sum fun _ _ => (hR _).2
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

#print axioms cosineRoof_deriv_bounded
#print axioms roofSum_hasDerivAt
#print axioms roofSum_deriv_linear
#print axioms roofSum_time_bounds

end
end AutonomousStrange
