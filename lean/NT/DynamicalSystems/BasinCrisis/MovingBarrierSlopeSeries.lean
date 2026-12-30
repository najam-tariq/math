import NT.DynamicalSystems.BasinCrisis.MovingBarrierSlopeSeriesJets

namespace BasinCrisis

open Finset Set Function
open scoped Topology

noncomputable section

private theorem summable_barrier_poly {q : ℝ} (hq : ‖q‖ < 1) (a b c : ℝ) :
    Summable (fun n : ℕ => (a+b*((n:ℝ)+1)+c*((n:ℝ)+1)^2)*q^(n+1)) := by
  have h₀ := (summable_geometric_of_norm_lt_one hq).mul_left (q*(a+b+c))
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left (q*(b+2*c))
  have h₂ := (summable_pow_mul_geometric_of_norm_lt_one 2 hq).mul_left (q*c)
  refine ((h₀.add h₁).add h₂).congr (fun n => ?_)
  dsimp only
  rw [pow_succ]
  ring

/-- The explicit majorants used to bound the slope and its first two
derivatives. -/
theorem barrier_series_majorants_summable {q M : ℝ} (hq : ‖q‖ < 1) :
    let A : MovingBarrierSeriesMajorants q M := {}
    Summable A.term ∧ Summable A.first ∧ Summable A.second := by
  intro A
  exact ⟨by simpa using summable_barrier_poly hq M 0 0,
    by simpa using summable_barrier_poly hq M (M^2) 0,
    summable_barrier_poly hq M (3*M^2) (M^3)⟩

private theorem barrier_term_zero_shift (g d : ℝ → ℝ) (α x : ℝ) :
    Real.exp (g x)*barrierSlopeTerm g d α 0 (x+α) = d x := by
  unfold barrierSlopeTerm barrierBackwardWeight
  rw [barrierBackwardSum_shift_succ g α 0 x]
  simp only [barrierBackwardSum,range_zero,sum_empty,add_zero,Nat.cast_zero,zero_add,one_mul,add_sub_cancel_right]
  rw [← mul_assoc,mul_comm (Real.exp (g x)) (d x),mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

private theorem barrier_term_shift_succ (g d : ℝ → ℝ) (α x : ℝ) (n : ℕ) :
    Real.exp (g x)*barrierSlopeTerm g d α (n+1) (x+α) = barrierSlopeTerm g d α n x := by
  have he : x+α-(((n+1:ℕ):ℝ)+1)*α=x-((n:ℝ)+1)*α := by push_cast; ring
  unfold barrierSlopeTerm barrierBackwardWeight
  rw [barrierBackwardSum_shift_succ g α (n+1) x,he]
  rw [← mul_assoc,mul_comm (Real.exp (g x)) _,mul_assoc,← Real.exp_add]
  congr 2
  ring

private theorem barrierBackwardSum_periodic {g : ℝ → ℝ} (hg : Periodic g 1) (α : ℝ) (n : ℕ) :
    Periodic (barrierBackwardSum g α n) 1 := by
  intro x
  unfold barrierBackwardSum
  apply sum_congr rfl
  intro i hi
  rw [show x+1-((i:ℝ)+1)*α=(x-((i:ℝ)+1)*α)+1 by ring,hg]

private theorem barrierSlopeTerm_periodic {g d : ℝ → ℝ}
    (hg : Periodic g 1) (hd : Periodic d 1) (α : ℝ) (n : ℕ) :
    Periodic (barrierSlopeTerm g d α n) 1 := by
  intro x
  unfold barrierSlopeTerm barrierBackwardWeight
  rw [barrierBackwardSum_periodic hg α (n+1),
    show x+1-((n:ℝ)+1)*α=(x-((n:ℝ)+1)*α)+1 by ring,hd]

private theorem barrier_tsum_norm_le {u bound : ℕ → ℝ} (h : Summable bound)
    (hU : ∀ n, ‖u n‖ ≤ bound n) : ‖∑' n, u n‖ ≤ ∑' n, bound n := by
  exact tsum_of_norm_bounded h.hasSum hU

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 4300 in
/-- The backward slope series is a real periodic twice continuously
differentiable solution, with quantitative bounds on both
derivatives. Only real second derivatives of the multiplier
logarithm and of the forcing are assumed. -/
theorem moving_barrier_slope_c2
    (α L M : ℝ) (hL : 0 < L)
    {g g₁ g₂ d d₁ d₂ : ℝ → ℝ}
    (hg : Periodic g 1) (hd : Periodic d 1)
    (hgL : ∀ x, L ≤ g x)
    (hgD : ∀ x, HasDerivAt g (g₁ x) x) (hgDD : ∀ x, HasDerivAt g₁ (g₂ x) x) (hgC : Continuous g₂)
    (hdD : ∀ x, HasDerivAt d (d₁ x) x) (hdDD : ∀ x, HasDerivAt d₁ (d₂ x) x) (hdC : Continuous d₂)
    (hg₁ : ∀ x, ‖g₁ x‖ ≤ M) (hg₂ : ∀ x, ‖g₂ x‖ ≤ M)
    (hd₀ : ∀ x, ‖d x‖ ≤ M) (hd₁ : ∀ x, ‖d₁ x‖ ≤ M) (hd₂ : ∀ x, ‖d₂ x‖ ≤ M) :
    let q := Real.exp (-L)
    let B : MovingBarrierSeriesMajorants q M := {}
    ∃ l : ℝ → ℝ, Periodic l 1 ∧ ContDiff ℝ 2 l ∧
      (∀ x, Real.exp (g x)*l (x+α) = l x+d x) ∧
      (∀ x, ‖l x‖ ≤ ∑' n, B.term n) ∧
      (∀ x, ‖deriv l x‖ ≤ ∑' n, B.first n) ∧
      (∀ x, ‖deriv (deriv l) x‖ ≤ ∑' n, B.second n) ∧
      (l = fun x => ∑' n, barrierSlopeTerm g d α n x) ∧
      (deriv l = fun x => ∑' n, barrierSlopeTermD g g₁ d d₁ α n x) := by
  intro q B
  let f := barrierSlopeTerm g d α
  let f₁ := barrierSlopeTermD g g₁ d d₁ α
  let f₂ := barrierSlopeTermDD g g₁ g₂ d d₁ d₂ α
  let l (x : ℝ) := ∑' n, f n x
  let l₁ (x : ℝ) := ∑' n, f₁ n x
  let l₂ (x : ℝ) := ∑' n, f₂ n x
  have hq : ‖q‖ < 1 := by
    change ‖Real.exp (-L)‖ < 1
    rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_lt_one_iff]
    exact neg_neg_of_pos hL
  obtain ⟨s₀,s₁,s₂⟩ := barrier_series_majorants_summable (M:=M) hq
  have h₀ n x : ‖f n x‖ ≤ B.term n := (barrier_slope_term_jet_bounds hgL hg₁ hg₂ hd₀ hd₁ hd₂ α n x).1
  have h₁ n x : ‖f₁ n x‖ ≤ B.first n := (barrier_slope_term_jet_bounds hgL hg₁ hg₂ hd₀ hd₁ hd₂ α n x).2.1
  have h₂ n x : ‖f₂ n x‖ ≤ B.second n := (barrier_slope_term_jet_bounds hgL hg₁ hg₂ hd₀ hd₁ hd₂ α n x).2.2
  have hf (x : ℝ) : Summable (fun n => f n x) := s₀.of_norm_bounded (fun n => h₀ n x)
  have hf₁ (x : ℝ) : Summable (fun n => f₁ n x) := s₁.of_norm_bounded (fun n => h₁ n x)
  have hl (x : ℝ) : HasDerivAt l (l₁ x) x :=
    hasDerivAt_tsum s₁ (barrierSlopeTerm_hasDerivAt hgD hdD α) h₁ (hf 0) x
  have hl₁ (x : ℝ) : HasDerivAt l₁ (l₂ x) x :=
    hasDerivAt_tsum s₂ (barrierSlopeTermD_hasDerivAt hgD hgDD hdD hdDD α) h₂ (hf₁ 0) x
  have hreal₁ : deriv l = l₁ := funext fun x => (hl x).deriv
  have hreal₂ : deriv l₁ = l₂ := funext fun x => (hl₁ x).deriv
  have hl₂ : Continuous l₂ := by
    apply continuous_tsum _ s₂ h₂
    intro n
    have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hgD x).continuousAt
    have cg₁ : Continuous g₁ := continuous_iff_continuousAt.mpr fun x => (hgDD x).continuousAt
    have cd : Continuous d := continuous_iff_continuousAt.mpr fun x => (hdD x).continuousAt
    have cd₁ : Continuous d₁ := continuous_iff_continuousAt.mpr fun x => (hdDD x).continuousAt
    unfold f₂ barrierSlopeTermDD barrierBackwardWeight barrierBackwardSum
    fun_prop
  have hCD₁ : ContDiff ℝ 1 l₁ := by
    rw [contDiff_one_iff_deriv,hreal₂]
    exact ⟨fun x => (hl₁ x).differentiableAt,hl₂⟩
  have hCD : ContDiff ℝ 2 l := by
    change ContDiff ℝ (1+1) l
    rw [contDiff_succ_iff_deriv,hreal₁]
    exact ⟨fun x => (hl x).differentiableAt,by simp,hCD₁⟩
  have hEq (x : ℝ) : Real.exp (g x)*l (x+α)=l x+d x := by
    have hm := (hf (x+α)).mul_left (Real.exp (g x))
    change Real.exp (g x)*(∑' n, f n (x+α)) = _
    rw [← (hf (x+α)).tsum_mul_left]
    rw [hm.tsum_eq_zero_add,barrier_term_zero_shift]
    have he : (fun n => Real.exp (g x)*f (n+1) (x+α)) = fun n => f n x :=
      funext fun n => barrier_term_shift_succ g d α x n
    rw [he,add_comm]
  refine ⟨l,?_,hCD,hEq,?_,?_,?_,rfl,hreal₁⟩
  · intro x
    exact tsum_congr (fun n => barrierSlopeTerm_periodic hg hd α n x)
  · intro x
    exact barrier_tsum_norm_le s₀ (fun n => h₀ n x)
  · intro x
    rw [hreal₁]
    exact barrier_tsum_norm_le s₁ (fun n => h₁ n x)
  · intro x
    rw [hreal₁,hreal₂]
    exact barrier_tsum_norm_le s₂ (fun n => h₂ n x)

/-- The first two slope bounds remain small even if the second
derivative of the forcing is only bounded. This distinction is
needed when the second phase derivative of the slope comes with a
cutoff factor vanishing on the critical axis. -/
theorem moving_barrier_slope_c2_mixed
    (α L M e : ℝ) (hL : 0 < L) (he : 0 ≤ e) (heM : e ≤ M)
    {g g₁ g₂ d d₁ d₂ : ℝ → ℝ}
    (hg : Periodic g 1) (hd : Periodic d 1)
    (hgL : ∀ x, L ≤ g x)
    (hgD : ∀ x, HasDerivAt g (g₁ x) x) (hgDD : ∀ x, HasDerivAt g₁ (g₂ x) x) (hgC : Continuous g₂)
    (hdD : ∀ x, HasDerivAt d (d₁ x) x) (hdDD : ∀ x, HasDerivAt d₁ (d₂ x) x) (hdC : Continuous d₂)
    (hg₁ : ∀ x, ‖g₁ x‖ ≤ M) (hg₂ : ∀ x, ‖g₂ x‖ ≤ M)
    (hd₀ : ∀ x, ‖d x‖ ≤ e) (hd₁ : ∀ x, ‖d₁ x‖ ≤ e) (hd₂ : ∀ x, ‖d₂ x‖ ≤ M) :
    let q := Real.exp (-L)
    let K := ∑' n : ℕ, (1+M*((n:ℝ)+1))*q^(n+1)
    let T : MovingBarrierSeriesMajorants q M := {}
    ∃ l : ℝ→ℝ, Periodic l 1 ∧ ContDiff ℝ 2 l ∧
      (∀ x, Real.exp (g x)*l (x+α)=l x+d x) ∧
      (∀ x, ‖l x‖ ≤ e*K) ∧ (∀ x, ‖deriv l x‖ ≤ e*K) ∧
      (∀ x, ‖deriv (deriv l) x‖ ≤ ∑' n, T.second n) := by
  intro q K T
  obtain ⟨l,hp,hc,hEq,_,_,hD₂,hl,hl₁⟩ := moving_barrier_slope_c2 α L M hL hg hd hgL hgD hgDD hgC
    hdD hdDD hdC hg₁ hg₂ (fun x => (hd₀ x).trans heM) (fun x => (hd₁ x).trans heM) hd₂
  have hq : ‖q‖ < 1 := by
    change ‖Real.exp (-L)‖ < 1
    rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_lt_one_iff]
    exact neg_neg_of_pos hL
  let k := fun n : ℕ => (1+M*((n:ℝ)+1))*q^(n+1)
  have hsum : Summable k := by
    simpa only [zero_mul,add_zero,k] using summable_barrier_poly hq 1 M 0
  have hb (n : ℕ) (x : ℝ) : ‖barrierBackwardWeight g α n x‖ ≤ q^(n+1) := by
    rw [Real.norm_of_nonneg (show 0 ≤ barrierBackwardWeight g α n x from Real.exp_nonneg _)]
    exact barrierBackwardWeight_bound hgL α n x
  have hm : 0 ≤ M := he.trans heM
  have hmul {a b A B : ℝ} (h₁ : ‖a‖ ≤ A) (h₂ : ‖b‖ ≤ B) : ‖a*b‖ ≤ A*B := by
    rw [norm_mul]
    exact mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)
  have hL₀ (n : ℕ) (x : ℝ) : ‖barrierSlopeTerm g d α n x‖ ≤ e*k n := by
    have h := hmul (hd₀ (x-((n:ℝ)+1)*α)) (hb n x)
    apply h.trans
    change e*q^(n+1) ≤ e*((1+M*((n:ℝ)+1))*q^(n+1))
    have hq₀ : 0 ≤ q := Real.exp_nonneg _
    have hn : 0 ≤ (n:ℝ)+1 := by positivity
    refine mul_le_mul_of_nonneg_left (le_of_eq (one_mul _).symm |>.trans ?_) he
    exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hm hn]) (pow_nonneg hq₀ _)
  have hL₁ (n : ℕ) (x : ℝ) : ‖barrierSlopeTermD g g₁ d d₁ α n x‖ ≤ e*k n := by
    have hS : ‖barrierBackwardSum g₁ α (n+1) x‖ ≤ ((n:ℝ)+1)*M := by
      simpa only [Nat.cast_add,Nat.cast_one] using barrierBackwardSum_norm_le hg₁ α (n+1) x
    have hfirst :
        ‖d₁ (x-((n:ℝ)+1)*α)-d (x-((n:ℝ)+1)*α)*barrierBackwardSum g₁ α (n+1) x‖ ≤
          e+e*(((n:ℝ)+1)*M) :=
      (norm_sub_le _ _).trans (add_le_add (hd₁ _) (hmul (hd₀ _) hS))
    exact (hmul hfirst (hb n x)).trans_eq (by unfold k; ring)
  refine ⟨l,hp,hc,hEq,?_,?_,hD₂⟩
  · intro x
    rw [hl]
    exact (barrier_tsum_norm_le (hsum.mul_left e) (fun n => hL₀ n x)).trans_eq tsum_mul_left
  · intro x
    rw [hl₁]
    exact (barrier_tsum_norm_le (hsum.mul_left e) (fun n => hL₁ n x)).trans_eq tsum_mul_left

#print axioms barrier_series_majorants_summable
#print axioms moving_barrier_slope_c2
#print axioms moving_barrier_slope_c2_mixed

end
end BasinCrisis
