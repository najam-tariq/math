import NT.DynamicalSystems.InformationDimension.StoppedMoments

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace FOY
noncomputable section
namespace Params

theorem cost_bounds (P : Params) (z : Bool) :
    min P.a₀ P.a₁ ≤ P.cost z ∧ P.cost z ≤ max P.a₀ P.a₁ := by
  cases z <;> simp [cost]

theorem minCost_pos (P : Params) : 0 < min P.a₀ P.a₁ := lt_min P.a₀_pos P.a₁_pos

theorem maxCost_pos (P : Params) : 0 < max P.a₀ P.a₁ :=
  P.a₀_pos.trans_le (le_max_left _ _)

theorem partialCost_mono (P : Params) (x : Address) : StrictMono (fun n => P.partialCost n x) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change walk P.cost x n < walk P.cost x n + P.cost (x n)
  exact lt_add_of_pos_right _ (P.minCost_pos.trans_le (P.cost_bounds _).1)

theorem partialCost_lower (P : Params) (n : ℕ) (x : Address) :
    (n:ℝ)*min P.a₀ P.a₁ ≤ P.partialCost n x := by
  induction n with
  | zero => simp [partialCost,walk]
  | succ n ih =>
    change (↑(n+1):ℝ)*min P.a₀ P.a₁ ≤ P.partialCost n x + P.cost (x n)
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (P.cost_bounds _).1

/-- A deterministic cap for the first hit, uniform over all infinite addresses. -/
theorem hit_bound (P : Params) (t : ℝ) : ∃ n : ℕ, ∀ x, t ≤ P.partialCost n x := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t/min P.a₀ P.a₁)
  exact ⟨n,fun x => ((div_lt_iff₀ P.minCost_pos).mp hn).le.trans (P.partialCost_lower n x)⟩

theorem exists_hit (P : Params) (t : ℝ) (x : Address) : ∃ n, t ≤ P.partialCost n x := by
  obtain ⟨n,hn⟩ := P.hit_bound t
  exact ⟨n,hn x⟩

def stopTime (P : Params) (t : ℝ) (x : Address) : ℕ := Nat.find (P.exists_hit t x)

theorem hit_at (P : Params) (t : ℝ) (x : Address) :
    t ≤ P.partialCost (P.stopTime t x) x :=
  Nat.find_spec (P.exists_hit t x)

theorem before_hit_iff (P : Params) (t : ℝ) (x : Address) (n : ℕ) :
    n < P.stopTime t x ↔ P.partialCost n x < t := by
  constructor
  · intro h
    exact lt_of_not_ge (Nat.find_min (P.exists_hit t x) h)
  · intro h
    by_contra! hn
    exact (not_lt_of_ge ((P.hit_at t x).trans ((P.partialCost_mono x).monotone hn))) h

theorem stopTime_le (P : Params) {t : ℝ} {N : ℕ} (hN : ∀ x, t ≤ P.partialCost N x) (x : Address) :
    P.stopTime t x ≤ N :=
  Nat.find_min' (P.exists_hit t x) (hN x)

theorem hit_overshoot (P : Params) {t : ℝ} (ht : 0 < t) (x : Address) :
    0 ≤ P.partialCost (P.stopTime t x) x - t ∧
      P.partialCost (P.stopTime t x) x - t < max P.a₀ P.a₁ := by
  refine ⟨sub_nonneg.mpr (P.hit_at t x),?_⟩
  have h0 : 0 < P.stopTime t x := (P.before_hit_iff t x 0).mpr ht
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  have hp : P.partialCost n x < t := (P.before_hit_iff t x n).mp (by omega)
  rw [hn]
  change P.partialCost n x + P.cost (x n) - t < _
  linarith only [hp,(P.cost_bounds (x n)).2]

theorem stopped_eq_walk_min (P : Params) (t : ℝ) (f : Bool → ℝ) (x : Address) (n : ℕ) :
    P.stopped t f x n = walk f x (min n (P.stopTime t x)) := by
  induction n with
  | zero => simp [stopped,walk]
  | succ n ih =>
    change P.stopped t f x n + (if P.partialCost n x < t then f (x n) else 0) = _
    rw [ih]
    by_cases h : n < P.stopTime t x
    · rw [if_pos ((P.before_hit_iff t x n).mp h),min_eq_left h.le,
        min_eq_left (Nat.succ_le_of_lt h),walk]
    · have hn : ¬ P.partialCost n x < t := fun e => h ((P.before_hit_iff t x n).mpr e)
      rw [if_neg hn,min_eq_right (Nat.le_of_not_gt h),
        min_eq_right ((Nat.le_of_not_gt h).trans (Nat.le_succ n)),add_zero]

theorem stopped_eq_firstHit (P : Params) {t : ℝ} {N : ℕ}
    (hN : ∀ x, t ≤ P.partialCost N x) (f : Bool → ℝ) (x : Address) :
    P.stopped t f x N = walk f x (P.stopTime t x) := by
  rw [P.stopped_eq_walk_min,min_eq_right (P.stopTime_le hN x)]

theorem walk_one (x : Address) (n : ℕ) : walk (fun _ => 1) x n = (n:ℝ) := by
  induction n with
  | zero => simp [walk]
  | succ n ih => rw [walk,ih,Nat.cast_succ]

theorem steps_eq_stopTime (P : Params) {t : ℝ} {N : ℕ}
    (hN : ∀ x, t ≤ P.partialCost N x) (x : Address) :
    P.steps t N x = (P.stopTime t x:ℝ) := by
  rw [steps,P.stopped_eq_firstHit hN,walk_one]

theorem walk_centered (P : Params) (x : Address) (n : ℕ) :
    walk P.centered x n = walk P.info x n - P.h * P.partialCost n x := by
  induction n with
  | zero => simp [walk,partialCost]
  | succ n ih =>
    simp only [partialCost] at *
    simp only [walk,ih,centered]
    ring

def stoppedCost (P : Params) (t : ℝ) (x : Address) : ℝ :=
  P.partialCost (P.stopTime t x) x

def stoppedCentered (P : Params) (t : ℝ) (x : Address) : ℝ :=
  walk P.centered x (P.stopTime t x)

theorem stoppedCentered_memLp (P : Params) (t : ℝ) :
    MemLp (P.stoppedCentered t) 2 P.addressLaw := by
  obtain ⟨N,hN⟩ := P.hit_bound t
  have he : P.stoppedCentered t = fun x => P.stopped t P.centered x N :=
    funext (fun x => (P.stopped_eq_firstHit hN P.centered x).symm)
  rw [he]
  exact (P.stopped_past t P.centered N).memLp _ 2

theorem firstHit_moments (P : Params) (t : ℝ) :
    (∫ x, P.stoppedCost t x ∂P.addressLaw) =
      P.A * (∫ x, (P.stopTime t x:ℝ) ∂P.addressLaw) ∧
    (∫ x, P.stoppedCentered t x ∂P.addressLaw) = 0 ∧
    (∫ x, (P.stoppedCentered t x)^2 ∂P.addressLaw) =
      P.v*P.K^2 * (∫ x, (P.stopTime t x:ℝ) ∂P.addressLaw) := by
  obtain ⟨N,hN⟩ := P.hit_bound t
  have hc : P.stoppedCost t = fun x => P.stopped t P.cost x N :=
    funext (fun x => (P.stopped_eq_firstHit hN P.cost x).symm)
  have hm : P.stoppedCentered t = P.mart t N :=
    funext (fun x => (P.stopped_eq_firstHit hN P.centered x).symm)
  have hτ : (fun x => (P.stopTime t x:ℝ)) = P.steps t N :=
    funext (fun x => (P.steps_eq_stopTime hN x).symm)
  rw [hc,hm,hτ]
  have hA := P.cost_average N
  rw [P.coord_average] at hA
  exact ⟨by simpa [hA] using P.stopped_mean t P.cost N, P.mart_mean t N, P.mart_square t N⟩

theorem firstHit_expected_time (P : Params) {t : ℝ} (ht : 0<t) :
    0 ≤ (∫ x, (P.stopTime t x:ℝ) ∂P.addressLaw) - t/P.A ∧
    (∫ x, (P.stopTime t x:ℝ) ∂P.addressLaw) - t/P.A ≤ max P.a₀ P.a₁/P.A := by
  obtain ⟨N,hN⟩ := P.hit_bound t
  have he : P.stoppedCost t = fun x => P.stopped t P.cost x N :=
    funext (fun x => (P.stopped_eq_firstHit hN P.cost x).symm)
  have hi : Integrable (P.stoppedCost t) P.addressLaw :=
    he.symm ▸ P.stopped_integrable t P.cost N
  have hl : t ≤ ∫ x, P.stoppedCost t x ∂P.addressLaw := by
    simpa using integral_mono (μ := P.addressLaw) (integrable_const t) hi (P.hit_at t)
  have hu : (∫ x, P.stoppedCost t x ∂P.addressLaw) ≤ t + max P.a₀ P.a₁ := by
    refine (integral_mono hi (integrable_const (t + max P.a₀ P.a₁)) (fun x => ?_)).trans_eq (by simp)
    exact (sub_lt_iff_lt_add.mp (P.hit_overshoot ht x).2).le.trans_eq (add_comm _ _)
  rw [(P.firstHit_moments t).1] at hl hu
  have h₁ : t/P.A ≤ ∫ x, (P.stopTime t x:ℝ) ∂P.addressLaw :=
    (div_le_iff₀ P.A_pos).mpr (by rwa [mul_comm])
  have h₂ : (∫ x, (P.stopTime t x:ℝ) ∂P.addressLaw) ≤ (t+max P.a₀ P.a₁)/P.A :=
    (le_div_iff₀ P.A_pos).mpr (by rwa [mul_comm])
  exact ⟨sub_nonneg.mpr h₁, by rw [add_div] at h₂; linarith only [h₂]⟩

/-- The variance of the stopped centered information walk differs from
the linear rate by a bounded amount, before adding the cell information error. -/
theorem firstHit_variance_rate (P : Params) {t : ℝ} (ht : 0<t) :
    |Var[P.stoppedCentered t;P.addressLaw]-P.varianceRate*t| ≤
      P.varianceRate * max P.a₀ P.a₁ := by
  obtain ⟨N,hN⟩ := P.hit_bound t
  have hc : P.stoppedCost t = fun x => P.stopped t P.cost x N :=
    funext (fun x => (P.stopped_eq_firstHit hN P.cost x).symm)
  have hi : Integrable (P.stoppedCost t) P.addressLaw := by
    rw [hc]
    exact P.stopped_integrable t P.cost N
  have hlo : t ≤ ∫ x, P.stoppedCost t x ∂P.addressLaw := by
    have hh := integral_mono (μ := P.addressLaw) (integrable_const t) hi (P.hit_at t)
    simpa using hh
  have hhi : (∫ x, P.stoppedCost t x ∂P.addressLaw) ≤ t + max P.a₀ P.a₁ := by
    have hh := integral_mono hi (integrable_const (t+max P.a₀ P.a₁)) (fun x =>
      show P.stoppedCost t x ≤ t+max P.a₀ P.a₁ from by
        have hx := (P.hit_overshoot ht x).2
        change P.stoppedCost t x - t < _ at hx
        linarith only [hx])
    simpa using hh
  have hM := P.firstHit_moments t
  have hvar : Var[P.stoppedCentered t;P.addressLaw] =
      P.varianceRate*(∫ x, P.stoppedCost t x ∂P.addressLaw) := by
    rw [variance_eq_sub (P.stoppedCentered_memLp t),hM.2.1,zero_pow (by decide : 2 ≠ 0),sub_zero]
    simp only [Pi.pow_apply]
    rw [hM.2.2,hM.1,varianceRate]
    field_simp [P.A_pos.ne']
  have hrate : 0 ≤ P.varianceRate :=
    div_nonneg (mul_nonneg P.v_pos.le (sq_nonneg _)) P.A_pos.le
  rw [hvar,← mul_sub, abs_mul, abs_of_nonneg hrate]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) hrate
  · linarith only [hlo,P.maxCost_pos]
  · linarith only [hhi]

#print axioms firstHit_moments
#print axioms firstHit_variance_rate
#print axioms firstHit_expected_time

end Params
end
end FOY
