import NT.RandomGraphs.Analyticity.Branching
import NT.RandomGraphs.Analyticity.Roots

namespace BJR
open Set Filter
open scoped Topology
noncomputable section

/-- The formulas for the offspring operator are the rows of the stated kernel. -/
theorem offspring_eq_kernel {f : Vector} (hf : cube f) (s : TypeIndex) :
    offspring f s = ∑' t, (kernel s t * mass t) * f t := by
  cases s with
  | none =>
    rw [tsum_option]
    · rw [congrFun weighted_row_hub none]
      simp_rw [congrFun weighted_row_hub (some _)]
      rfl
    · rw [summable_option]
      simp_rw [congrFun weighted_row_hub (some _)]
      exact cube_summable hf
  | some i =>
    have he (j : ℕ) :
        kernel (some i) (some j) * mass (some j) * f (some j) =
          if j=i then f (some i) else 0 := by
      rw [congrFun (weighted_row_leaf i) (some j)]
      change (if j=i then (1:ℝ) else 0)*f (some j) = _
      split
      · rename_i h
        subst j
        simp
      · simp
    rw [tsum_option]
    · rw [congrFun (weighted_row_leaf i) none]
      simp_rw [he]
      rw [(hasSum_ite_eq _ _).tsum_eq]
      exact add_comm _ _
    · rw [summable_option]
      simp_rw [he]
      exact (hasSum_ite_eq _ _).summable

def params (c : ℝ) : ℝ × ℝ := (c,survival c none)

theorem params_domain {c : ℝ} (hc : c∈Ioo (3/4:ℝ) (5/4)) :
    params c ∈ domain := by
  refine ⟨hc,⟨?_,survival_lt_one (by linarith [hc.1]) none⟩⟩
  change 9/10 < survival c none
  linarith [survival_hub_high hc.1.le]

theorem survival_leaf_eq {c : ℝ} (hc : c∈Ioo (3/4:ℝ) (5/4)) (i : ℕ) :
    survival c (some i) = leafRoot (bridge i) (params c) := by
  have h0 : 0≤c := by linarith [hc.1]
  refine leaf_root_eq (bridge_pos i) (bridge_small i) (params_domain hc)
    ⟨survival_leaf_pos hc.1.le i,survival_lt_one h0 _⟩ ?_
  have h := hazard_survival h0 (some i)
  change hazard (survival c (some i)) = c*(survival c (some i)+bridge i*survival c none) at h
  change hazard (survival c (some i))-c*survival c (some i)-c*bridge i*survival c none = 0
  linarith only [h]

def leafFeedback (p : ℝ × ℝ) : ℝ := ∑' i, feedback i*leafRoot (bridge i) p

theorem feedback_equation {c : ℝ} (hc : c∈Ioo (3/4:ℝ) (5/4)) :
    hazard (survival c none) = c*(8*survival c none+leafFeedback (params c)) := by
  have h := hazard_survival (by linarith [hc.1]) none
  change hazard (survival c none) =
    c*(8*survival c none+∑' i,feedback i*survival c (some i)) at h
  simpa only [survival_leaf_eq hc,leafFeedback] using h

theorem rho_leaf_eq {c : ℝ} (hc : c∈Ioo (3/4:ℝ) (5/4)) :
    rho c = (1/2)*survival c none+∑' i,leafMass i*leafRoot (bridge i) (params c) := by
  simpa only [survival_leaf_eq hc] using rho_eq (c := c) (by linarith [hc.1])

/-- The hub already forces a positive giant-fraction candidate at a smaller parameter. -/
theorem rho_three_quarters_pos : 0 < rho (3/4) := by
  rw [rho_eq (by norm_num : (0:ℝ)≤3/4)]
  refine add_pos_of_pos_of_nonneg ?_ (tsum_nonneg fun i =>
    mul_nonneg (leafMass_pos i).le (survival_cube (by norm_num) _).1)
  apply mul_pos (by norm_num)
  linarith [survival_hub_high (c := 3/4) le_rfl]

def truncatedKernelIntegral (c : ℝ) (n : ℕ) : ℝ :=
  ∑' p : TypeIndex × TypeIndex, mass p.1 * (min (c * kernel p.1 p.2) n * mass p.2)

theorem truncatedKernelIntegral_tendsto {c : ℝ} (hc : 0≤c) :
    Tendsto (truncatedKernelIntegral c) atTop
      (𝓝 (∑' p : TypeIndex × TypeIndex, mass p.1 * (c * kernel p.1 p.2 * mass p.2))) := by
  let bound (p : TypeIndex × TypeIndex) :=
    c * (mass p.1 * (kernel p.1 p.2 * mass p.2))
  refine tendsto_tsum_of_dominated_convergence (bound := bound)
    (pair_summable.mul_left c) ?_ ?_
  · intro p
    obtain ⟨N,hN⟩ := exists_nat_gt (c*kernel p.1 p.2)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : c * kernel p.1 p.2 ≤ (n:ℝ) := hN.le.trans (by exact_mod_cast hn)
    simp [min_eq_left hh]
  · filter_upwards with n p
    have hcn := mul_nonneg hc (kernel_nonneg p.1 p.2)
    have h : 0 ≤ mass p.1 * (min (c * kernel p.1 p.2) (n:ℝ) * mass p.2) :=
      mul_nonneg (mass_pos p.1).le
      (mul_nonneg (le_min hcn (Nat.cast_nonneg _)) (mass_pos p.2).le)
    rw [Real.norm_of_nonneg h]
    calc
      _ ≤ mass p.1 * (c*kernel p.1 p.2*mass p.2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (mass_pos p.2).le) (mass_pos p.1).le
      _ = bound p := by dsimp [bound]; ring

#print axioms survival_leaf_eq
#print axioms feedback_equation
#print axioms rho_three_quarters_pos
#print axioms truncatedKernelIntegral_tendsto
end
end BJR
