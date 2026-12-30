import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFifthMovingArcs
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveDyadicParameterBudget
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveWeightedReturnWindow

namespace AutonomousStrange.BaseProjective

open Set
open scoped BigOperators ENNReal
noncomputable section

/-- The moving return window squares at every stage. Its separation
multiplier grows only geometrically, so the ratios remain summable. -/
def squareHorizon (A j : ℕ) : ℕ := A^(2^j)

def scaleGapMultiplier (j : ℕ) : ℕ := 512*2^j

theorem squareHorizon_succ (A j : ℕ) :
    squareHorizon A (j+1)=(squareHorizon A j)^2 := by
  unfold squareHorizon
  rw [pow_succ 2 j,pow_mul]

theorem squareHorizon_ge_linear (A j : ℕ) (hA : 2 ≤ A) :
    A*2^j ≤ squareHorizon A j := by
  induction j with
  | zero => simp [squareHorizon]
  | succ j hj =>
    have h₂ : 2 ≤ squareHorizon A j :=
      hA.trans ((by
        simpa only [mul_one] using Nat.mul_le_mul_left A
          (show 1 ≤ 2^j from pow_pos (by decide : 0 < (2:ℕ)) j) :
        A ≤ A*2^j).trans hj)
    rw [pow_succ,squareHorizon_succ,pow_two,←mul_assoc]
    exact (Nat.mul_le_mul_right 2 hj).trans (Nat.mul_le_mul_left _ h₂)

/-- Even after reserving the large separation multiplier, the
candidate block can begin at least 32 times the previous horizon. -/
theorem squareHorizon_return_lower (A j : ℕ) (hA : 65536 ≤ A) :
    32*squareHorizon A j ≤ squareHorizon A (j+1)/(4*scaleGapMultiplier j) := by
  have hg : 0 < 4*scaleGapMultiplier j := by unfold scaleGapMultiplier; positivity
  apply (Nat.le_div_iff_mul_le hg).mpr
  rw [squareHorizon_succ,pow_two]
  calc
    _ = squareHorizon A j*(65536*2^j) := by unfold scaleGapMultiplier; ring
    _ ≤ _ := Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_right _ hA).trans (squareHorizon_ge_linear A j (by omega)))

/-- The double-exponential horizon is still at most b to the
current horizon's exponent, uniformly for one fixed b. -/
theorem squareHorizon_next_exclusion_power (A j S : ℕ) (b : ℝ)
    (hb : 1 ≤ b) (hA : 2 ≤ A) (hSA : 4*S≤A) (hAb : (A:ℝ)≤b^S) :
    (squareHorizon A (j+2):ℝ) ≤ b^(squareHorizon A j) := by
  have hscale : S*(2^(j+2)) ≤ squareHorizon A j := by
    rw [pow_add,show (2:ℕ)^2=4 from rfl,show S*(2^j*4)=4*S*2^j by ring]
    exact (Nat.mul_le_mul_right _ hSA).trans (squareHorizon_ge_linear A j hA)
  unfold squareHorizon
  rw [Nat.cast_pow]
  calc
    _ ≤ (b^S)^(2^(j+2)) := pow_le_pow_left₀ (Nat.cast_nonneg _) hAb _
    _ = b^(S*(2^(j+2))) := by rw [pow_mul]
    _ ≤ b^(A^(2^j)) := pow_le_pow_right₀ hb hscale

def realDyadicStageLoss (j : ℕ) : ℝ := (4:ℝ)⁻¹*((2:ℝ)⁻¹)^j

theorem realDyadicStageLoss_pos (j : ℕ) : 0 < realDyadicStageLoss j := by
  unfold realDyadicStageLoss
  positivity

theorem realDyadicStageLoss_ofReal (j : ℕ) :
    ENNReal.ofReal (realDyadicStageLoss j)=dyadicStageLoss j := by
  unfold realDyadicStageLoss dyadicStageLoss
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (4:ℝ)),ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2:ℝ))]
  norm_num

theorem realDyadicStageLoss_ge_inv_pow (A j : ℕ) (b : ℝ) (hb : 2 ≤ b) (hA : 2 ≤ A) :
    (b⁻¹)^(squareHorizon A j) ≤ realDyadicStageLoss j := by
  have hb₀ : 0 < b := by linarith
  have hi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hj : j+2 ≤ squareHorizon A j := by
    have hp : j+1 ≤ 2^j := Nat.lt_two_pow_self (n := j)
    have hh : 2*(2^j) ≤ squareHorizon A j :=
      (Nat.mul_le_mul_right _ hA).trans (squareHorizon_ge_linear A j hA)
    omega
  have hb2 : b⁻¹ ≤ (2:ℝ)⁻¹ := inv_anti₀ (by norm_num) hb
  calc
    _ ≤ (b⁻¹)^(j+2) := pow_le_pow_of_le_one (inv_nonneg.mpr hb₀.le) hi hj
    _ ≤ ((2:ℝ)⁻¹)^(j+2) := pow_le_pow_left₀ (inv_nonneg.mpr hb₀.le) hb2 _
    _ = _ := by unfold realDyadicStageLoss; rw [pow_add]; norm_num; ring

/-- The return lower bound pays uniformly for exponential width:
there is no later scale at which the numerical estimate requires
a new lower threshold for b. -/
theorem squareHorizon_strip_width (b : ℝ) (hb : 24 ≤ b) {A j q : ℕ}
    (hA : 65536 ≤ A) (hq : squareHorizon A (j+1)/(4*scaleGapMultiplier j) ≤ q) :
    secondBaseDiameter b q ≤ 3*(b⁻¹)^(16*squareHorizon A j) := by
  have hπ : 8/Real.pi ≤ 3 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_gt_three])
  have hq' : 32*squareHorizon A j ≤ q := (squareHorizon_return_lower A j hA).trans hq
  unfold secondBaseDiameter
  exact mul_le_mul hπ (pow_le_pow_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ (by linarith)) (by omega)) (by positivity) (by norm_num)

/-- The two width inequalities for the relative exclusion are
uniform in stage for the squared horizons. The parent-radius and
selected-return lower bounds are explicit hypotheses to be carried
by each actual branch. -/
theorem squareHorizon_relative_width_bounds (b σ c η : ℝ) {A S j q : ℕ} {d : ℝ}
    (hb : 24 ≤ b) (hσ : 0 < σ) (hc : 0 < c) (hη : 0 < η)
    (hA : 65536 ≤ A) (hSA : 4*S≤A) (hAb : (A:ℝ)≤b^S)
    (hbσ : 33/σ ≤ b) (hbη : 4608/(c*η) ≤ b)
    (hd : c*(b⁻¹)^(2*squareHorizon A j) ≤ d)
    (hq : squareHorizon A (j+1)/(4*scaleGapMultiplier j) ≤ q) :
    let T := squareHorizon A (j+2)
    let w := secondBaseDiameter b q
    11*w ≤ σ/(T:ℝ)^2 ∧ 1536*(T:ℝ)*w ≤ realDyadicStageLoss j*d*η := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let H := squareHorizon A j
  let T := squareHorizon A (j+2)
  let w := secondBaseDiameter b q
  have hH : 0 < H := by unfold H squareHorizon; positivity
  have hTpos : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by unfold T squareHorizon; positivity)
  have hTle : (T:ℝ) ≤ b^H := squareHorizon_next_exclusion_power A j S b (by linarith)
    (by omega) hSA hAb
  have hw : w ≤ 3*(b⁻¹)^(16*H) := squareHorizon_strip_width b hb hA hq
  have hκ : (b⁻¹)^H ≤ realDyadicStageLoss j :=
    realDyadicStageLoss_ge_inv_pow A j b (by linarith) (by omega)
  have hdpos : 0 ≤ d := (show 0 ≤ c*(b⁻¹)^(2*H) by positivity).trans hd
  have hinv (a k : ℕ) (hk : k ≤ a) :
      b^k*(b⁻¹)^a ≤ (b⁻¹)^(a-k) := by
    conv_lhs => rw [show a=k+(a-k) by omega,pow_add,←mul_assoc,←mul_pow,
      mul_inv_cancel₀ hb₀.ne',one_pow,one_mul]
  have hpow (a : ℕ) (ha : 1 ≤ a) : (b⁻¹)^a ≤ b⁻¹ := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (by linarith : 1 ≤ b)) ha
  constructor
  · have hbσ' : 33/b ≤ σ := (div_le_iff₀ hb₀).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ hσ).mp hbσ)
    apply (le_div_iff₀ (sq_pos_of_pos hTpos)).mpr
    have hsq : (T:ℝ)^2 ≤ b^(2*H) := by
      calc
        _ ≤ (b^H)^2 := pow_le_pow_left₀ hTpos.le hTle 2
        _ = _ := by rw [←pow_mul,mul_comm H 2]
    calc
      _ ≤ (11*(3*(b⁻¹)^(16*H)))*b^(2*H) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hsq (by positivity) (by positivity)
      _ = 33*(b^(2*H)*(b⁻¹)^(16*H)) := by ring
      _ ≤ 33*(b⁻¹)^(16*H-2*H) := mul_le_mul_of_nonneg_left (hinv _ _ (by omega)) (by norm_num)
      _ ≤ 33/b := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (hpow _ (by omega)) (by norm_num)
      _ ≤ σ := hbσ'
  · have hbη' : 4608*b⁻¹ ≤ c*η := by
      rw [←div_eq_mul_inv]
      apply (div_le_iff₀ hb₀).mpr
      rw [mul_comm (c*η) b]
      exact (div_le_iff₀ (mul_pos hc hη)).mp hbη
    have htail : (b⁻¹)^(16*H-H) ≤ b⁻¹*(b⁻¹)^(3*H) := by
      rw [←pow_succ']
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith : 1 ≤ b)) (by omega)
    calc
      _ ≤ 1536*(b^H)*(3*(b⁻¹)^(16*H)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTle (by norm_num)) hw
          (secondBaseDiameter_pos b hb₀ q).le (by positivity)
      _ = 4608*(b^H*(b⁻¹)^(16*H)) := by ring
      _ ≤ 4608*(b⁻¹)^(16*H-H) := mul_le_mul_of_nonneg_left (hinv _ _ (by omega)) (by norm_num)
      _ ≤ 4608*(b⁻¹*(b⁻¹)^(3*H)) := mul_le_mul_of_nonneg_left htail (by norm_num)
      _ = (4608*b⁻¹)*(b⁻¹)^(3*H) := by ring
      _ ≤ (c*η)*(b⁻¹)^(3*H) := mul_le_mul_of_nonneg_right hbη' (by positivity)
      _ = ((b⁻¹)^H*(c*(b⁻¹)^(2*H)))*η := by rw [show 3*H=H+2*H by omega,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hκ hd (by positivity) (realDyadicStageLoss_pos j).le) hη.le

#print axioms squareHorizon_return_lower
#print axioms squareHorizon_next_exclusion_power
#print axioms realDyadicStageLoss_ofReal
#print axioms squareHorizon_relative_width_bounds

end
end AutonomousStrange.BaseProjective
