import NT.StatisticsAndLearning.GibbsFilter.PathFilter

namespace ParticleGibbs
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000

/-- The unweighted observation supplied to the algorithm. The two numbers
in direct are the conditional probabilities of that observed direct bit. -/
structure Observed where
  direct : ℕ → Bool → ℝ
  direct_lo : ∀ t θ, 1/5≤direct t θ
  direct_hi : ∀ t θ, direct t θ≤1
  sensor : ℕ → Bool

def Path : ℕ → Type
  | 0 => PUnit
  | n+1 => Path n × Bool

instance pathFinite (n : ℕ) : Fintype (Path n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n h => letI := h; exact inferInstanceAs (Fintype (Path n × Bool))

def last : (n : ℕ) → Path n → Bool
  | 0,_=>false
  | _+1, x => x.2

def bit (b : Bool) : ℝ := if b then 1 else 0

def transProb (t : ℕ) (θ : Bool) (x : Path t) (y : Bool) : ℝ :=
  let a : ℝ := if t=0 then 1/2 else 1/4+bit (last t x)/4+bit θ/4
  if y then a else 1-a

theorem trans_bounds (t : ℕ) (θ : Bool) (x : Path t) (y : Bool) :
    1/4≤transProb t θ x y ∧ transProb t θ x y≤3/4 := by
  cases t with
  | zero => cases θ <;> cases y <;> norm_num [transProb,bit]
  | succ t =>
    cases θ <;> cases y <;> cases hx : last (t+1) x <;>
      norm_num [transProb,bit,hx]

theorem trans_sum (t : ℕ) (θ : Bool) (x : Path t) :
    ∑ y : Bool, transProb t θ x y=1 := by
  simp [Fintype.sum_bool,transProb]

def sensorProb (x v : Bool) : ℝ :=
  let a : ℝ := (9+2*bit x)/20
  if v then a else 1-a

theorem sensor_bounds (x v : Bool) : 9/20 ≤ sensorProb x v ∧ sensorProb x v≤11/20 := by
  cases x <;> cases v <;> norm_num [sensorProb,bit]

def obsWeight (D : Observed) (t : ℕ) (θ y : Bool) : ℝ :=
  D.direct t θ * sensorProb y (D.sensor t)

theorem weight_bounds (D : Observed) (t : ℕ) (θ y : Bool) :
    9/100≤obsWeight D t θ y ∧ obsWeight D t θ y≤1 := by
  have h := sensor_bounds y (D.sensor t)
  have hP := (D.direct_lo t θ)
  have hQ := (D.direct_hi t θ)
  refine ⟨(by norm_num : (9/100:ℝ)=(1/5)*(9/20)) ▸
    mul_le_mul hP h.1 (by norm_num) (by linarith),?_⟩
  have hd := mul_le_mul hQ h.2 (by linarith [h.1]) (by norm_num)
  unfold obsWeight
  linarith

def pathJoint (D : Observed) : (t : ℕ) → Path t → Bool → ℝ
  | 0,_,_ => 1/2
  | t+1, x, θ => pathJoint D t x.1 θ * transProb t θ x.1 x.2 * obsWeight D t θ x.2

theorem pathJoint_pos (D : Observed) (t : ℕ) (x : Path t) (θ : Bool) :
    0<pathJoint D t x θ := by
  induction t with
  | zero => norm_num [pathJoint]
  | succ t ih => exact mul_pos (mul_pos (ih x.1)
      (by linarith [(trans_bounds t θ x.1 x.2).1])) (by linarith [(weight_bounds D t θ x.2).1])

def pathMass (D : Observed) (t : ℕ) (x : Path t) : ℝ := ∑ θ : Bool, pathJoint D t x θ

theorem pathMass_pos (D : Observed) (t : ℕ) (x : Path t) : 0<pathMass D t x := by
  unfold pathMass
  exact sum_pos (fun θ _ => pathJoint_pos D t x θ) ⟨false,mem_univ _⟩

def gibbs (D : Observed) (t : ℕ) (x : Path t) : Law Bool where
  mass θ := pathJoint D t x θ / pathMass D t x
  nonneg θ := div_nonneg (pathJoint_pos D t x θ).le (pathMass_pos D t x).le
  total := by rw [←sum_div,←pathMass,div_self (pathMass_pos D t x).ne']

def propose (D : Observed) (t : ℕ) (x : Path t) : Law (Bool×Bool) where
  mass m := (gibbs D t x).mass m.1 * transProb t m.1 x m.2
  nonneg m := mul_nonneg ((gibbs D t x).nonneg _) (by linarith [(trans_bounds t m.1 x m.2).1])
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [←mul_sum,trans_sum,mul_one]
    exact (gibbs D t x).total

/-- A mark stores the static parameter draw and the full proposed path.
Only extensions of the old path have positive mass. -/
def Mark (t : ℕ) := Path (t+1) × Bool
instance markFinite (t : ℕ) : Fintype (Mark t) := inferInstanceAs (Fintype (Path (t+1) × Bool))

def markProposal (D : Observed) (t : ℕ) (x : Path t) : Law (Mark t) :=
  (propose D t x).map (fun m => ((x,m.2),m.1))

def actualStep (D : Observed) (t : ℕ) : Step (Path t) (Path (t+1)) (Mark t) where
  proposal := markProposal D t
  next m := m.1
  weight m := obsWeight D t m.2 m.1.2
  positive m := by linarith [(weight_bounds D t m.2 m.1.2).1]

def model (D : Observed) : Scheme Path Mark where
  start := PUnit.unit
  step := actualStep D
  lo := 9/100
  hi := 1
  lo_pos := by norm_num
  low t m := (weight_bounds D t m.2 m.1.2).1
  high t m := (weight_bounds D t m.2 m.1.2).2

theorem q_joint (D : Observed) (t : ℕ) (x : Path t) (h : Path (t+1) → ℝ) :
    pathMass D t x * (actualStep D t).q h x =
      ∑ y : Bool, pathMass D (t+1) (x,y) * h (x,y) := by
  have hp : pathMass D t x ≠ 0 := (pathMass_pos D t x).ne'
  have hF (θ : Bool) : pathMass D t x * (gibbs D t x).mass θ=pathJoint D t x θ := by
    unfold gibbs
    field_simp [hp]
  calc
    _ = ∑ θ : Bool, ∑ y : Bool, pathJoint D (t+1) (x,y) θ*h (x,y) := by
      unfold actualStep Step.q markProposal
      rw [Law.mean_map]
      unfold Law.mean propose
      rw [Fintype.sum_prod_type, mul_sum]
      apply sum_congr rfl
      intro θ _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      change pathMass D t x * (((gibbs D t x).mass θ * transProb t θ x y) *
        (obsWeight D t θ y * h (x,y))) = _
      rw [show ∀ a b c d e : ℝ, a*((b*c)*(d*e))=(a*b)*c*d*e by intros; ring, hF]
      rfl
    _ = _ := by
      rw [sum_comm]
      simp only [pathMass,sum_mul]

theorem evidence_from_model (D : Observed) (t : ℕ) (h : Path t → ℝ) :
    (model D).gamma t h = ∑ x : Path t, pathMass D t x * h x := by
  induction t with
  | zero =>
    change h PUnit.unit = ∑ x : PUnit, pathMass D 0 x*h x
    simp [pathMass,pathJoint]
  | succ t ih =>
    change (model D).gamma t ((actualStep D t).q h) =
      ∑ x : Path t × Bool, pathMass D (t+1) x*h x
    rw [ih,Fintype.sum_prod_type]
    simp_rw [q_joint]

end
end ParticleGibbs
