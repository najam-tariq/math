import NT.DynamicalSystems.AutonomousAttractor.SmoothPhaseWindow
import NT.DynamicalSystems.AutonomousAttractor.ResponseCertificate

namespace AutonomousStrange

open Set Filter Function
open scoped Topology NNReal
noncomputable section

def circleTest (s : Bool) (x : UnitAddCircle) : ℝ :=
  if s then (AddCircle.toCircle x : ℂ).im else (AddCircle.toCircle x : ℂ).re

theorem circleTest_coe (s : Bool) (x : ℝ) :
    circleTest s (x:UnitAddCircle) =
      if s then Real.sin (2*Real.pi*x) else Real.cos (2*Real.pi*x) := by
  simp only [circleTest,AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re]

theorem circleTest_smooth (s : Bool) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => circleTest s (x:UnitAddCircle)) := by
  cases s
  · simp only [circleTest_coe,Bool.false_eq_true,if_false]; fun_prop
  · simp only [circleTest_coe,if_true]; fun_prop

theorem circleTest_bounded (s : Bool) (x : UnitAddCircle) : |circleTest s x| ≤ 1 := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [circleTest_coe]
  split
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

theorem circleTest_separates {x y : UnitAddCircle} (h : x ≠ y) :
    ∃ s : Bool, circleTest s x≠circleTest s y := by
  by_contra! hs
  apply h
  apply AddCircle.injective_toCircle (show (1:ℝ)≠0 by norm_num)
  apply Subtype.ext
  apply Complex.ext
  · simpa [circleTest] using hs false
  · simpa [circleTest] using hs true

theorem circleTest_lipschitz (s : Bool) : ∃ L : ℝ≥0, LipschitzWith L (circleTest s) := by
  let c : ℝ≥0 := ⟨2*Real.pi,by positivity⟩
  let r (x : ℝ) := if s then Real.sin (2*Real.pi*x) else Real.cos (2*Real.pi*x)
  have hscale : LipschitzWith c (fun x : ℝ => 2*Real.pi*x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |2*Real.pi*x-2*Real.pi*y| ≤ (2*Real.pi)*|x-y|
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
  have hr : Periodic r 1 := by
    intro x
    unfold r
    rw [mul_add,mul_one,Real.sin_add_two_pi,Real.cos_add_two_pi]
  have hL : LipschitzWith c r := by
    cases s
    · simpa only [r,Bool.false_eq_true,if_false,Function.comp_def,one_mul] using Real.lipschitzWith_cos.comp hscale
    · simpa only [r,if_true,Function.comp_def,one_mul] using Real.lipschitzWith_sin.comp hscale
  have he : (hr.lift : UnitAddCircle → ℝ) = circleTest s := by
    funext x
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (circleTest_coe s a).symm
  exact ⟨c,he ▸ periodic_lift_lipschitz hr hL⟩

/-- The fixed library selects a rational contraction, one rational smooth
phase window, and one of the two fiber coordinates. -/
abbrev SmoothResponseChoice := {q : ℚ // 0<q ∧ q<1} × RationalWindow × Bool

def responseChoiceRho (i : SmoothResponseChoice) : ℝ := i.1.1

theorem responseChoiceRho_pos (i : SmoothResponseChoice) : 0 < responseChoiceRho i := by
  unfold responseChoiceRho
  exact_mod_cast i.1.2.1

theorem responseChoiceRho_lt_one (i : SmoothResponseChoice) : responseChoiceRho i < 1 := by
  unfold responseChoiceRho
  exact_mod_cast i.1.2.2

def responseChoiceForce (i : SmoothResponseChoice) (θ φ : UnitAddCircle) : ℝ :=
  rationalBump i.2.1 θ * circleTest i.2.2 φ

theorem responseChoiceForce_smooth (i : SmoothResponseChoice) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ × ℝ => responseChoiceForce i (z.1:UnitAddCircle) (z.2:UnitAddCircle)) :=
  ((rationalBump_smooth i.2.1).comp contDiff_fst).mul ((circleTest_smooth i.2.2).comp contDiff_snd)

variable {X : Type*} [MetricSpace X]

def responseChoiceOn (i : SmoothResponseChoice) (phase fiber : X→UnitAddCircle) (x : X) : ℝ :=
  responseChoiceForce i (phase x) (fiber x)

theorem responseChoiceOn_bound (i : SmoothResponseChoice) (phase fiber : X→UnitAddCircle) (x : X) :
    |responseChoiceOn i phase fiber x| ≤ 1 := by
  rw [responseChoiceOn,responseChoiceForce,abs_mul,abs_of_nonneg (rationalBump_bounds _ _).1]
  exact (mul_le_mul (rationalBump_bounds _ _).2 (circleTest_bounded _ _) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

theorem responseChoiceOn_lipschitz (i : SmoothResponseChoice) {phase fiber : X→UnitAddCircle}
    {J K : ℝ≥0} (hJ : LipschitzWith J phase) (hK : LipschitzWith K fiber) :
    ∃ C, LipschitzWith C (responseChoiceOn i phase fiber) := by
  obtain ⟨B,hB⟩ := rationalBump_lipschitz i.2.1
  obtain ⟨L,hL⟩ := circleTest_lipschitz i.2.2
  let b (x : X) := rationalBump i.2.1 (phase x)
  let w (x : X) := circleTest i.2.2 (fiber x)
  refine ⟨B*J+L*K,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have hb := (hB.comp hJ).dist_le_mul x y
  have hw := (hL.comp hK).dist_le_mul x y
  change |b x-b y| ≤ ((B*J:ℝ≥0):ℝ)*dist x y at hb
  change |w x-w y| ≤ ((L*K:ℝ≥0):ℝ)*dist x y at hw
  have hb₁ : |b x| ≤ 1 :=
    (abs_of_nonneg (show 0≤b x from (rationalBump_bounds _ _).1)).le.trans (rationalBump_bounds _ _).2
  have hw₁ : |w y| ≤ 1 := circleTest_bounded _ _
  change |b x*w x-b y*w y| ≤ ((B*J+L*K:ℝ≥0):ℝ)*dist x y
  rw [show b x*w x-b y*w y=b x*(w x-w y)+(b x-b y)*w y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,NNReal.coe_add,add_mul]
  have ht₁ := mul_le_mul hb₁ hw (abs_nonneg _) zero_le_one
  have ht₂ := mul_le_mul hb hw₁ (abs_nonneg _) (by positivity)
  simpa only [one_mul,mul_one,add_comm] using add_le_add ht₁ ht₂

/-- Precisely the exponential same-phase pair needed for the response
construction. This structure does not assert such pairs for the original base. -/
structure SmoothResponsePair (F : X ≃ₜ X) (phase fiber : X→UnitAddCircle) where
  x : X
  y : X
  different : fiber x ≠ fiber y
  k : ℝ
  A : ℝ
  k_nonneg : 0 ≤ k
  k_lt_one : k < 1
  contraction : ∀ n, dist ((F^[n]) x) ((F^[n]) y) ≤ A*k^n
  forward : ∀ n, phase ((F^[n]) x) = phase ((F^[n]) y)
  backward : ∀ n, phase ((F.symm^[n]) x) = phase ((F.symm^[n]) y)
  forward_ne : ∀ n, phase ((F^[n+1]) x) ≠ phase x
  backward_ne : ∀ n, phase ((F.symm^[n+1]) x) ≠ phase x

theorem smoothResponseChoice_exists (F : X ≃ₜ X) {phase fiber : X→UnitAddCircle}
    (hphase : Continuous phase) {L : ℝ≥0} (hfiber : LipschitzWith L fiber)
    (d : SmoothResponsePair F phase fiber) :
    ∃ i : SmoothResponseChoice,
      ¬ ∃ K : ℝ≥0, LipschitzWith K (responseGraph F (responseChoiceRho i) (responseChoiceOn i phase fiber)) := by
  obtain ⟨q,hqk,hq1⟩ := exists_rat_btwn d.k_lt_one
  have hq0 : (0:ℝ)<q := d.k_nonneg.trans_lt hqk
  let r : {q : ℚ // 0<q ∧ q<1} := ⟨q,by exact_mod_cast hq0,by exact_mod_cast hq1⟩
  obtain ⟨s,hs⟩ := circleTest_separates d.different
  obtain ⟨B,hB⟩ := circleTest_lipschitz s
  obtain ⟨v,ht⟩ := exists_nonLipschitz_response_from_windows rationalBump rationalBump_window
    F hq0 hq1 d.k_nonneg hqk (show (0:ℝ)≤1 by norm_num) hphase (hB.comp hfiber)
      (fun z => circleTest_bounded s (fiber z)) hs d.contraction d.forward d.backward d.forward_ne d.backward_ne
  exact ⟨(r,v,s),ht.2.2.2⟩

#print axioms circleTest_separates
#print axioms responseChoiceForce_smooth
#print axioms smoothResponseChoice_exists

end
end AutonomousStrange
