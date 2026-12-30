import NT.DynamicalSystems.InformationDimension.AddressLaw

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace FOY
noncomputable section

namespace Params

def walk (f : Bool → ℝ) (x : Address) : ℕ → ℝ
  | 0 => 0
  | n+1 => walk f x n + f (x n)

def partialCost (P : Params) (n : ℕ) (x : Address) : ℝ := walk P.cost x n

def stopped (P : Params) (t : ℝ) (f : Bool → ℝ) (x : Address) : ℕ → ℝ
  | 0 => 0
  | n+1 => stopped P t f x n + if P.partialCost n x < t then f (x n) else 0

def active (P : Params) (t : ℝ) (n : ℕ) (x : Address) : ℝ :=
  if P.partialCost n x < t then 1 else 0

def steps (P : Params) (t : ℝ) (n : ℕ) (x : Address) : ℝ := P.stopped t (fun _ => 1) x n

def mart (P : Params) (t : ℝ) (n : ℕ) (x : Address) : ℝ := P.stopped t P.centered x n

theorem walk_past (f : Bool → ℝ) (n : ℕ) : UsesPast n (fun x => walk f x n) := by
  induction n with
  | zero => intro x y h; rfl
  | succ n ih =>
    intro x y h
    simp only [walk]
    have he : walk f x n = walk f y n := ih x y (fun i hi => h i (hi.trans (Nat.lt_succ_self n)))
    rw [he,h n (Nat.lt_succ_self n)]

theorem stopped_past (P : Params) (t : ℝ) (f : Bool → ℝ) (n : ℕ) :
    UsesPast n (fun x => P.stopped t f x n) := by
  induction n with
  | zero => intro x y h; rfl
  | succ n ih =>
    intro x y h
    have hp i (hi : i < n) := h i (hi.trans (Nat.lt_succ_self n))
    simp only [stopped]
    have he : P.stopped t f x n = P.stopped t f y n := ih x y hp
    have hc : P.partialCost n x = P.partialCost n y := walk_past P.cost n x y hp
    rw [he,hc,h n (Nat.lt_succ_self n)]

theorem active_past (P : Params) (t : ℝ) (n : ℕ) : UsesPast n (P.active t n) := by
  intro x y h
  have he : P.partialCost n x = P.partialCost n y := walk_past P.cost n x y h
  simp only [active,he]

theorem stopped_integrable (P : Params) (t : ℝ) (f : Bool → ℝ) (n : ℕ) :
    Integrable (fun x => P.stopped t f x n) P.addressLaw :=
  memLp_one_iff_integrable.1 ((P.stopped_past t f n).memLp _ 1)

theorem steps_succ (P : Params) (t : ℝ) (n : ℕ) (x : Address) :
    P.steps t (n+1) x = P.steps t n x + P.active t n x := rfl

theorem integral_steps_succ (P : Params) (t : ℝ) (n : ℕ) :
    (∫ x, P.steps t (n+1) x ∂P.addressLaw) =
    (∫ x, P.steps t n x ∂P.addressLaw) + (∫ x, P.active t n x ∂P.addressLaw) := by
  simp_rw [P.steps_succ]
  exact integral_add (P.stopped_integrable t _ n)
    (memLp_one_iff_integrable.1 ((P.active_past t n).memLp _ 1))

/-- Finite-cap Wald identity, here derived by factoring each increment
against the finite past. This cap will be taken at a deterministic bound for the first hit. -/
theorem stopped_mean (P : Params) (t : ℝ) (f : Bool → ℝ) (n : ℕ) :
    (∫ x, P.stopped t f x n ∂P.addressLaw) =
      ((1-P.p)*f false+P.p*f true)*(∫ x, P.steps t n x ∂P.addressLaw) := by
  induction n with
  | zero => simp [stopped,steps]
  | succ n ih =>
    have hnext (x : Address) : P.stopped t f x (n+1) =
        P.stopped t f x n + P.active t n x * f (x n) := by
      simp only [stopped,active]
      split <;> simp_all
    have hp : UsesPast (n+1) (fun x => P.active t n x * f (x n)) := by
      intro x y h
      dsimp only
      rw [(P.active_past t n).mono (Nat.le_succ n) x y h,h n (Nat.lt_succ_self n)]
    simp_rw [hnext]
    rw [integral_add (P.stopped_integrable t f n)
      (memLp_one_iff_integrable.1 (hp.memLp _ 1)),
      (P.active_past t n).integrate_mul_current f, P.integral_steps_succ, ih]
    ring

theorem mart_mean (P : Params) (t : ℝ) (n : ℕ) :
    (∫ x, P.mart t n x ∂P.addressLaw) = 0 := by
  have hm := P.stopped_mean t P.centered n
  have hz := P.centered_average n
  rw [P.coord_average] at hz
  simpa [mart,hz] using hm

/-- Exact square identity. The single cross term in the induction has a
past-measurable factor and its new centered increment has mean zero. -/
theorem mart_square (P : Params) (t : ℝ) (n : ℕ) :
    (∫ x, (P.mart t n x)^2 ∂P.addressLaw) =
      P.v*P.K^2*(∫ x, P.steps t n x ∂P.addressLaw) := by
  induction n with
  | zero => simp [mart,stopped,steps]
  | succ n ih =>
    let F (x : Address) := 2 * P.mart t n x * P.active t n x
    have hF : UsesPast n F := by
      intro x y h
      dsimp [F,mart]
      have he : P.stopped t P.centered x n = P.stopped t P.centered y n :=
        P.stopped_past t P.centered n x y h
      rw [he,P.active_past t n x y h]
    have hnext (x : Address) : (P.mart t (n+1) x)^2 =
        ((P.mart t n x)^2 + F x * P.centered (x n)) +
          P.active t n x * (P.centered (x n))^2 := by
      simp only [F, mart, active, stopped]
      by_cases h : P.partialCost n x < t <;> simp [h] <;> ring
    have hM : UsesPast n (fun x => (P.mart t n x)^2) := by
      intro x y h
      dsimp [mart]
      have he : P.stopped t P.centered x n = P.stopped t P.centered y n :=
        P.stopped_past t P.centered n x y h
      rw [he]
    have hL : UsesPast (n+1) (fun x => F x * P.centered (x n)) := by
      intro x y h
      dsimp only
      rw [hF.mono (Nat.le_succ n) x y h,h n (Nat.lt_succ_self n)]
    have hR : UsesPast (n+1) (fun x => P.active t n x * (P.centered (x n))^2) := by
      intro x y h
      dsimp only
      rw [(P.active_past t n).mono (Nat.le_succ n) x y h,h n (Nat.lt_succ_self n)]
    have hz := P.centered_average n
    have hv := P.centered_square_average n
    rw [P.coord_average] at hz
    rw [P.coord_average (f := fun b => (P.centered b)^2)] at hv
    have hM' := memLp_one_iff_integrable.1 (hM.memLp P.addressLaw 1)
    have hL' := memLp_one_iff_integrable.1 (hL.memLp P.addressLaw 1)
    have hR' := memLp_one_iff_integrable.1 (hR.memLp P.addressLaw 1)
    simp_rw [hnext]
    have hML : Integrable (fun x => (P.mart t n x)^2 + F x * P.centered (x n)) P.addressLaw :=
      hM'.add hL'
    rw [integral_add hML hR',integral_add hM' hL',ih,
      hF.integrate_mul_current P.centered,hz,
      (P.active_past t n).integrate_mul_current (fun b => (P.centered b)^2),hv,
      P.integral_steps_succ]
    ring

#print axioms stopped_mean
#print axioms mart_square

end Params
end
end FOY
