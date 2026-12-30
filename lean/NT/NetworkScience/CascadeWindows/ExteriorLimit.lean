import NT.NetworkScience.CascadeWindows.ThresholdBlocks
import NT.NetworkScience.CascadeWindows.RootedPatterns
import NT.NetworkScience.CascadeWindows.DegreeCriterion

open Finset Filter ProbabilityTheory Real unitInterval
open scoped Topology NNReal ENNReal Nat unitInterval BigOperators

namespace Watts

noncomputable def poissonTest (L : Law) (z : ℝ) (d : ℕ) : ℝ :=
  ∑' k, mass z k * vulnerability L (d+k)

theorem poissonTest_nonneg (L : Law) {z : ℝ} (hz : 0 ≤ z) {d : ℕ} (hd : 0 < d) :
    0 ≤ poissonTest L z d :=
  tsum_nonneg (fun k => mul_nonneg (mass_nonneg hz k)
    (vulnerability_bounds L (by omega : 0 < d+k)).1)

theorem response_eq_z_poissonTest (L : Law) (z : ℝ) :
    response L z = z * poissonTest L z 2 := by
  unfold response poissonTest expSeries mass
  rw [← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [Nat.add_comm 2 k]
  ring

theorem testedMass_ne_top (p : I) (n k : ℕ) : testedMass p n k ≠ ⊤ := by
  unfold testedMass
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top ENNReal.coe_ne_top))
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)

theorem markedTestSum_ne_top (p : I) (L : Law) (d n : ℕ) :
    markedTestSum p L d n ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr
    (fun k _ => ENNReal.mul_ne_top (testedMass_ne_top p n k) ENNReal.ofReal_ne_top)

theorem testedMass_toReal (p : I) (n k : ℕ) :
    (testedMass p n k).toReal = (n.choose k:ℝ)*(p:ℝ)^k*(1-(p:ℝ))^(n-k) := by
  simp only [testedMass,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_natCast,ENNReal.coe_toReal]
  rfl

/-- Along a fixed finite path, the number t of vertices outside it
grows with the graph. The edge probability remains z/(t+c+1),
with c+1 the number of vertices on the prescribed path. -/
theorem shifted_mean_limit (z : ℝ) (c : ℕ) :
    Tendsto (fun t : ℕ => (t:ℝ)*(z/(((t+c+1:ℕ):ℝ)))) atTop (𝓝 z) := by
  have hden : Tendsto (fun t : ℕ => (((t+c+1:ℕ):ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (c+1))
  have hzero : Tendsto (fun t : ℕ =>
      ((c+1:ℕ):ℝ)*z / (((t+c+1:ℕ):ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hc : Tendsto (fun _ : ℕ => z) atTop (𝓝 z) := tendsto_const_nhds
  have h := hc.sub hzero
  rw [sub_zero] at h
  apply h.congr
  intro t
  simp only [Nat.cast_add,Nat.cast_one]
  have hp : (t:ℝ)+(c:ℝ)+1 ≠ 0 := by positivity
  field_simp [hp]
  ring

theorem markedTestSum_toReal_tsum (p : I) (L : Law) {d : ℕ} (hd : 0 < d) (t : ℕ) :
    (markedTestSum p L d t).toReal =
      ∑' k, (t.choose k:ℝ)*(p:ℝ)^k*(1-(p:ℝ))^(t-k) * vulnerability L (d+k) := by
  unfold markedTestSum
  have hfin (k : Fin (t+1)) : testedMass p t k.val *
      ENNReal.ofReal (vulnerability L (d+k.val)) ≠ ⊤ :=
    ENNReal.mul_ne_top (testedMass_ne_top p t k.val) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_sum (fun k _ => hfin k),tsum_eq_sum (s:=range (t+1))]
  · let F := fun k : ℕ => (t.choose k:ℝ)*(p:ℝ)^k*(1-(p:ℝ))^(t-k) * vulnerability L (d+k)
    calc
      _ = ∑ k : Fin (t+1), F k.val := by
        apply sum_congr rfl
        intro k _
        dsimp [F]
        rw [ENNReal.toReal_mul,testedMass_toReal,
          ENNReal.toReal_ofReal (vulnerability_bounds L (by omega : 0 < d+k.val)).1]
      _ = _ := Fin.sum_univ_eq_sum_range F (t+1)
  · intro k hk
    have h : t<k := by simpa using hk
    simp [Nat.choose_eq_zero_of_lt h]

/-- The marked binomial test converges including all excess degrees,
for a fixed number of prescribed vertices removed from the exterior. -/
theorem shifted_marked_test_limit (L : Law) {z : ℝ} (hz : 0 ≤ z)
    {d : ℕ} (hd : 0 < d) (c : ℕ) :
    Tendsto (fun t : ℕ => (markedTestSum (erParam z (t+c)) L d t).toReal)
      atTop (𝓝 (poissonTest L z d)) := by
  simp_rw [markedTestSum_toReal_tsum _ L hd]
  unfold poissonTest
  apply tendsto_tsum_of_dominated_convergence
    (bound := fun k : ℕ => z^k/(k ! : ℝ)) (Real.summable_pow_div_factorial z)
  · intro k
    have h := (ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop k
      (shifted_mean_limit z c)).mul_const (vulnerability L (d+k))
    unfold mass
    rw [← mul_div_assoc]
    apply h.congr'
    obtain ⟨N,hN⟩ := exists_nat_gt z
    filter_upwards [eventually_ge_atTop N] with n hn
    have he : z ≤ ((n+c:ℕ):ℝ)+1 := by
      have hx : (N:ℝ) ≤ n := by exact_mod_cast hn
      push_cast
      linarith only [hN,hx,(show 0 ≤ (c:ℝ) from Nat.cast_nonneg c)]
    rw [erParam_value hz he]
    simp only [Nat.cast_add,Nat.cast_one]
  · apply Eventually.of_forall
    intro n k
    let p : ℝ := erParam z (n+c)
    have hp₀ : 0 ≤ p := (erParam z (n+c)).property.1
    have hp₁ : p ≤ 1 := (erParam z (n+c)).property.2
    have hpn : (n:ℝ)*p ≤ z := by
      have hden : 0 < ((n+c:ℕ):ℝ)+1 := by positivity
      have hp' : p ≤ z/(((n+c:ℕ):ℝ)+1) := by
        unfold p erParam
        change max 0 (min (z/(((n+c:ℕ):ℝ)+1)) 1) ≤ _
        exact max_le (div_nonneg hz hden.le) (min_le_left _ _)
      have hn' : (n:ℝ) ≤ ((n+c:ℕ):ℝ)+1 := by push_cast; linarith only [(show 0 ≤ (c:ℝ) from Nat.cast_nonneg c)]
      exact (mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg n)).trans
        (by
          rw [← mul_div_assoc,div_le_iff₀ hden]
          simpa only [mul_comm z] using mul_le_mul_of_nonneg_right hn' hz)
    have hv := vulnerability_bounds L (show 0 < d+k by omega)
    change ‖(n.choose k:ℝ)*p^k*(1-p)^(n-k)*vulnerability L (d+k)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp₀ _))
        (pow_nonneg (sub_nonneg.mpr hp₁) _)) hv.1)]
    calc
      _ ≤ (n.choose k:ℝ)*p^k := by
        rw [mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp₀ _))
          (mul_le_one₀ (pow_le_one₀ (sub_nonneg.mpr hp₁) (sub_le_self _ hp₀))
            hv.1 hv.2)
      _ ≤ ((n:ℝ)^k/(k !:ℝ))*p^k :=
        mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k n) (pow_nonneg hp₀ _)
      _ = ((n:ℝ)*p)^k/(k !:ℝ) := by rw [mul_pow]; ring
      _ ≤ z^k/(k !:ℝ) := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hp₀) hpn _) (by positivity)

theorem exterior_marked_test_limit (L : Law) {z : ℝ} (hz : 0 ≤ z) (m : ℕ) :
    Tendsto (fun n : ℕ => (markedTestSum (erParam z n) L 2 (n+1-(m+2))).toReal)
      atTop (𝓝 (poissonTest L z 2)) := by
  have h := (shifted_marked_test_limit L hz (show 0 < (2:ℕ) by decide) (m+1)).comp
    (tendsto_sub_atTop_nat (m+1))
  apply h.congr'
  filter_upwards [eventually_ge_atTop (m+1)] with n hn
  have e : n-(m+1)+(m+1)=n := Nat.sub_add_cancel hn
  change (markedTestSum (erParam z (n-(m+1)+(m+1))) L 2 (n-(m+1))).toReal = _
  rw [e,show n-(m+1)=n+1-(m+2) by omega]

#print axioms exterior_marked_test_limit

end Watts
