import Mathlib

namespace BasinCrisis

open Set Filter Finset
open scoped Topology

noncomputable section

/-- A decreasing strip mesh with positive limiting width. -/
def newtonMeshWidth (s w : ℝ) (n : ℕ) : ℝ := s+w*(1/2:ℝ)^n

theorem newtonMesh_gap (s w : ℝ) (n : ℕ) :
    newtonMeshWidth s w n - newtonMeshWidth s w (n+1) = (w/2)*(1/2:ℝ)^n := by
  unfold newtonMeshWidth
  rw [pow_succ]
  ring

theorem newtonMesh_gap_pos (s : ℝ) {w : ℝ} (hw : 0 < w) (n : ℕ) :
    0 < newtonMeshWidth s w n - newtonMeshWidth s w (n+1) := by
  rw [newtonMesh_gap]
  positivity

theorem newtonMesh_lower (s : ℝ) {w : ℝ} (hw : 0 < w) (n : ℕ) : s < newtonMeshWidth s w n := by
  unfold newtonMeshWidth
  have h : 0 < w*(1/2:ℝ)^n := by positivity
  linarith

theorem newtonMesh_tendsto (s w : ℝ) : Tendsto (newtonMeshWidth s w) atTop (𝓝 s) := by
  have h : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [newtonMeshWidth,mul_zero,add_zero] using tendsto_const_nhds.add (h.const_mul w)

theorem newtonMesh_loss (s w : ℝ) (n p : ℕ) :
    1/(newtonMeshWidth s w n-newtonMeshWidth s w (n+1))^p =
      (1/(w/2)^p)*((2:ℝ)^p)^n := by
  rw [newtonMesh_gap,mul_pow,one_div, mul_inv, ← inv_pow, ← inv_pow]
  have he : (((1/2:ℝ)⁻¹)^n)^p = ((2:ℝ)^p)^n := by
    rw [show (1/2:ℝ)⁻¹ = 2 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [← inv_pow (1/2:ℝ) n, he, one_div, inv_pow]

/-- The rescaled Newton error is bounded by a successive square.
The unscaled estimate allows an exponential loss in step number. -/
def newtonTolerance (A b q : ℝ) (n : ℕ) : ℝ := q^(2^n : ℕ)/(A*b^(n+1))

theorem newtonTolerance_succ {A b q : ℝ} (hA : 0 < A) (hb : 0 < b) (n : ℕ) :
    A*b^n*(newtonTolerance A b q n)^2 = newtonTolerance A b q (n+1) := by
  unfold newtonTolerance
  have hq : q^(2^(n+1) : ℕ) = (q^(2^n : ℕ))^2 := by
    rw [pow_succ, pow_mul]
  rw [hq]
  rw [show n+1+1 = n+2 by omega, show b^(n+2) = b^n*b^2 by rw [pow_add],
    show b^(n+1) = b^n*b by rw [pow_succ]]
  field_simp [hA.ne',hb.ne']

private theorem newton_succ_le_pow_two (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem newtonTolerance_geometric {A b q : ℝ} (hA : 0 < A) (hb : 1 ≤ b)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) :
    newtonTolerance A b q n ≤ (1/A)*q^(n+1) := by
  have hden : A ≤ A*b^(n+1) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hb) hA.le
  have hp : q^(2^n : ℕ) ≤ q^(n+1) := by
    apply pow_le_pow_of_le_one hq hq'
    exact newton_succ_le_pow_two n
  unfold newtonTolerance
  calc
    _ ≤ q^(2^n : ℕ)/A := div_le_div_of_nonneg_left (by positivity) hA hden
    _ ≤ q^(n+1)/A := div_le_div_of_nonneg_right hp hA.le
    _ = _ := by ring

theorem newtonTolerance_correction {A b B q : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) :
    B*b^n*newtonTolerance A b q n ≤ (B/(A*b))*q^(n+1) := by
  have hp : q^(2^n : ℕ) ≤ q^(n+1) :=
    pow_le_pow_of_le_one hq hq' (newton_succ_le_pow_two n)
  calc
    _ = (B/(A*b))*q^(2^n : ℕ) := by
      unfold newtonTolerance
      rw [pow_succ]
      field_simp [hA.ne',hb.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (div_nonneg hB (mul_pos hA hb).le)

#print axioms newtonMesh_gap
#print axioms newtonMesh_loss
#print axioms newtonTolerance_succ
#print axioms newtonTolerance_correction

end
end BasinCrisis
