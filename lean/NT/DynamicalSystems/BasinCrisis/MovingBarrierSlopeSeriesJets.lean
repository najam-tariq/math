import NT.DynamicalSystems.BasinCrisis.Barrier

namespace BasinCrisis

open Finset Set
open scoped Topology

noncomputable section

/-- Backward sums of the logarithm of the expanding multiplier. -/
def barrierBackwardSum (g : ℝ → ℝ) (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range n, g (x-((i:ℝ)+1)*α)

def barrierBackwardWeight (g : ℝ → ℝ) (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-barrierBackwardSum g α (n+1) x)

def barrierSlopeTerm (g d : ℝ → ℝ) (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  d (x-((n:ℝ)+1)*α)*barrierBackwardWeight g α n x

def barrierSlopeTermD (g g₁ d d₁ : ℝ → ℝ) (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  let u := x-((n:ℝ)+1)*α
  (d₁ u-d u*barrierBackwardSum g₁ α (n+1) x)*barrierBackwardWeight g α n x

def barrierSlopeTermDD (g g₁ g₂ d d₁ d₂ : ℝ → ℝ) (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  let u := x-((n:ℝ)+1)*α
  let v := barrierBackwardSum g₁ α (n+1) x
  let w := barrierBackwardSum g₂ α (n+1) x
  (d₂ u-2*d₁ u*v+d u*(v^2-w))*barrierBackwardWeight g α n x

private theorem deriv_shift_real {f f₁ : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f₁ x) x) (a x : ℝ) :
    HasDerivAt (fun x => f (x-a)) (f₁ (x-a)) x := by
  have hh : HasDerivAt (fun x : ℝ => x-a) 1 x := (hasDerivAt_id x).sub_const a
  simpa only [Function.comp_def,mul_one] using (hf (x-a)).comp x hh

theorem barrierBackwardSum_hasDerivAt {g g₁ : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g₁ x) x)
    (α : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (barrierBackwardSum g α n) (barrierBackwardSum g₁ α n x) x := by
  unfold barrierBackwardSum
  exact HasDerivAt.fun_sum (fun i _ => deriv_shift_real hg (((i:ℝ)+1)*α) x)

private theorem weight_hasDerivAt {g g₁ : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g₁ x) x)
    (α : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (barrierBackwardWeight g α n)
      (barrierBackwardWeight g α n x * (-barrierBackwardSum g₁ α (n+1) x)) x :=
  (barrierBackwardSum_hasDerivAt hg α (n+1) x).neg.exp

theorem barrierSlopeTerm_hasDerivAt {g g₁ d d₁ : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g₁ x) x) (hd : ∀ x, HasDerivAt d (d₁ x) x)
    (α : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (barrierSlopeTerm g d α n) (barrierSlopeTermD g g₁ d d₁ α n x) x := by
  unfold barrierSlopeTerm barrierSlopeTermD
  convert (deriv_shift_real hd (((n:ℝ)+1)*α) x).mul (weight_hasDerivAt hg α n x) using 1 <;> ring

theorem barrierSlopeTermD_hasDerivAt {g g₁ g₂ d d₁ d₂ : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g₁ x) x) (hg₁ : ∀ x, HasDerivAt g₁ (g₂ x) x)
    (hd : ∀ x, HasDerivAt d (d₁ x) x) (hd₁ : ∀ x, HasDerivAt d₁ (d₂ x) x)
    (α : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (barrierSlopeTermD g g₁ d d₁ α n) (barrierSlopeTermDD g g₁ g₂ d d₁ d₂ α n x) x := by
  unfold barrierSlopeTermD barrierSlopeTermDD
  have h := (deriv_shift_real hd₁ (((n:ℝ)+1)*α) x).sub
    ((deriv_shift_real hd (((n:ℝ)+1)*α) x).mul (barrierBackwardSum_hasDerivAt hg₁ α (n+1) x))
  convert h.mul (weight_hasDerivAt hg α n x) using 1 <;> simp only [Pi.sub_apply,Pi.mul_apply] <;> ring

theorem barrierBackwardSum_shift_succ (g : ℝ → ℝ) (α : ℝ) (n : ℕ) (x : ℝ) :
    barrierBackwardSum g α (n+1) (x+α) = g x+barrierBackwardSum g α n x := by
  unfold barrierBackwardSum
  rw [Finset.sum_range_succ']
  have he₀ : x+α-(((0:ℕ):ℝ)+1)*α = x := by push_cast; ring
  rw [he₀,add_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  congr 1
  push_cast
  ring

theorem barrierBackwardWeight_bound {g : ℝ → ℝ} {L : ℝ} (hg : ∀ x, L ≤ g x)
    (α : ℝ) (n : ℕ) (x : ℝ) : barrierBackwardWeight g α n x ≤ Real.exp (-L)^(n+1) := by
  have hv : (n+1:ℕ)*L ≤ barrierBackwardSum g α (n+1) x := by
    unfold barrierBackwardSum
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_le_sum (fun i (_ : i ∈ range (n+1)) => hg (x-((i:ℝ)+1)*α)))
  unfold barrierBackwardWeight
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith)

theorem barrierBackwardSum_norm_le {g : ℝ → ℝ} {M : ℝ} (hg : ∀ x, ‖g x‖ ≤ M)
    (α : ℝ) (n : ℕ) (x : ℝ) : ‖barrierBackwardSum g α n x‖ ≤ (n:ℝ)*M := by
  unfold barrierBackwardSum
  exact (norm_sum_le _ _).trans (by
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_le_sum (fun i (_ : i ∈ range n) => hg (x-((i:ℝ)+1)*α))))

structure MovingBarrierSeriesMajorants (q M : ℝ) where
  term : ℕ → ℝ := fun n => M*q^(n+1)
  first : ℕ → ℝ := fun n => (M+M^2*((n:ℝ)+1))*q^(n+1)
  second : ℕ → ℝ := fun n => (M+3*M^2*((n:ℝ)+1)+M^3*((n:ℝ)+1)^2)*q^(n+1)

/-- Each backward-series term and both real derivatives have a
summable polynomial-geometric majorant on the whole real axis. -/
theorem barrier_slope_term_jet_bounds
    {g g₁ g₂ d d₁ d₂ : ℝ → ℝ} {L M : ℝ}
    (hg : ∀ x, L ≤ g x) (hg₁ : ∀ x, ‖g₁ x‖ ≤ M) (hg₂ : ∀ x, ‖g₂ x‖ ≤ M)
    (hd : ∀ x, ‖d x‖ ≤ M) (hd₁ : ∀ x, ‖d₁ x‖ ≤ M) (hd₂ : ∀ x, ‖d₂ x‖ ≤ M)
    (α : ℝ) (n : ℕ) (x : ℝ) :
    let A : MovingBarrierSeriesMajorants (Real.exp (-L)) M := {}
    ‖barrierSlopeTerm g d α n x‖ ≤ A.term n ∧
      ‖barrierSlopeTermD g g₁ d d₁ α n x‖ ≤ A.first n ∧
      ‖barrierSlopeTermDD g g₁ g₂ d d₁ d₂ α n x‖ ≤ A.second n := by
  let u := x-((n:ℝ)+1)*α
  let N := (n:ℝ)+1
  let v := barrierBackwardSum g₁ α (n+1) x
  let w := barrierBackwardSum g₂ α (n+1) x
  let p := barrierBackwardWeight g α n x
  let q := Real.exp (-L)
  have hM := (norm_nonneg _).trans (hd u)
  have hN : 0 ≤ N := by unfold N; positivity
  have hP₀ : 0 ≤ p := Real.exp_nonneg _
  have hP : ‖p‖ ≤ q^(n+1) := by rw [Real.norm_of_nonneg hP₀]; exact barrierBackwardWeight_bound hg α n x
  have hv : ‖v‖ ≤ N*M := by simpa only [Nat.cast_add,Nat.cast_one] using barrierBackwardSum_norm_le hg₁ α (n+1) x
  have hw : ‖w‖ ≤ N*M := by simpa only [Nat.cast_add,Nat.cast_one] using barrierBackwardSum_norm_le hg₂ α (n+1) x
  have hmul {a b A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a*b‖ ≤ A*B := by
    rw [norm_mul]
    exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  have hD : ‖d₁ u-d u*v‖ ≤ M+M^2*N :=
    ((norm_sub_le _ _).trans (add_le_add (hd₁ _) (hmul (hd _) hv))).trans_eq (by ring)
  have hv₂ : ‖v^2‖ ≤ (N*M)^2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hvw := (norm_sub_le (v^2) w).trans (add_le_add hv₂ hw)
  have hDD₁ := hmul (hmul (show ‖(2:ℝ)‖ ≤ 2 by norm_num) (hd₁ u)) hv
  have hDD₂ := hmul (hd u) hvw
  have hDD : ‖d₂ u-2*d₁ u*v+d u*(v^2-w)‖ ≤ M+3*M^2*N+M^3*N^2 :=
    ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hd₂ _) hDD₁)) hDD₂)).trans_eq
      (by ring)
  exact ⟨hmul (hd _) hP,hmul hD hP,hmul hDD hP⟩

#print axioms barrierSlopeTerm_hasDerivAt
#print axioms barrierSlopeTermD_hasDerivAt
#print axioms barrier_slope_term_jet_bounds

end
end BasinCrisis
