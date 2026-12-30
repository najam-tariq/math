import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveUniformScaleArithmetic

namespace AutonomousStrange.BaseProjective

open Set
open scoped BigOperators
noncomputable section

/-- A newly chosen return adds at most a geometrically summable
recovery ratio. -/
theorem scaleGap_ratio_bound (j q D : ℕ) (hq : 2≤q) (hD : 2*scaleGapMultiplier j*q ≤ D+1) :
    ((q+2:ℕ):ℝ)/((D+1:ℕ):ℝ) ≤ (512:ℝ)⁻¹*((2:ℝ)⁻¹)^j := by
  let K := scaleGapMultiplier j
  have hK : 0 < K := by dsimp [K,scaleGapMultiplier]; positivity
  have hKr : 0 < (K:ℝ) := by exact_mod_cast hK
  have hD₀ : 0 < ((D+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_pos D)
  have hn : (K:ℝ)*((q+2:ℕ):ℝ) ≤ ((D+1:ℕ):ℝ) := by
    exact_mod_cast ((Nat.mul_le_mul_left K (show q+2 ≤ 2*q by omega)).trans
      ((show K*(2*q)=2*K*q by ring).symm ▸ hD))
  have hFrac : ((q+2:ℕ):ℝ)/((D+1:ℕ):ℝ) ≤ 1/(K:ℝ) := by
    apply (div_le_div_iff₀ hD₀ hKr).mpr
    rw [one_mul,mul_comm]
    exact hn
  refine hFrac.trans_eq ?_
  unfold K scaleGapMultiplier
  push_cast
  rw [one_div,mul_inv,inv_pow]

/-- The total of the new recovery ratios is bounded uniformly
in the number of stages. A fixed earlier budget of 1/40 and all
the new ratios fit the common 1/30 threshold. -/
theorem scaleGap_ratios_fit (old : ℝ) (j : ℕ) (ratio : ℕ→ℝ)
    (hOld : old≤1/40) (h : ∀ i∈Finset.range j, ratio i ≤ (512:ℝ)⁻¹*((2:ℝ)⁻¹)^i) :
    old+∑ i∈Finset.range j,ratio i ≤ 1/30 := by
  have hsum : (∑ i∈Finset.range j,ratio i) ≤ 1/256 := by
    refine (Finset.sum_le_sum h).trans ?_
    rw [←Finset.mul_sum]
    have hgeo : (∑ i∈Finset.range j, ((2:ℝ)⁻¹)^i) ≤ 2 := by
      have hs : Summable (fun i : ℕ => ((2:ℝ)⁻¹)^i) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact (hs.sum_le_tsum (Finset.range j) (fun _ _ => by positivity)).trans_eq tsum_geometric_inv_two
    exact (mul_le_mul_of_nonneg_left hgeo (by positivity)).trans_eq (by norm_num)
  linarith only [hOld,hsum]

/-- The aggregate old window radii remain bounded by twice the
preceding horizon, even along a branch whose return choices vary. -/
theorem squareHorizon_earlier_radii (A S₀ : ℕ) (hA : 3≤A) (h₀ : S₀≤A)
    (q : ℕ→ℕ) (hq : ∀ i, q i ≤ squareHorizon A (i+1)) (j : ℕ) :
    S₀+(∑ i∈Finset.range j,(q i+1))≤2*squareHorizon A j := by
  induction j with
  | zero =>
    have h : S₀ ≤ 2*A := by omega
    simpa [squareHorizon] using h
  | succ j ih =>
    rw [Finset.sum_range_succ,←add_assoc]
    have hH : 3 ≤ squareHorizon A j := by
      exact hA.trans ((by
        simpa only [mul_one] using Nat.mul_le_mul_left A
          (show 1≤2^j from pow_pos (by decide : 0 < (2:ℕ)) j) :
        A≤A*2^j).trans (squareHorizon_ge_linear A j (by omega)))
    have hHH : 3*squareHorizon A j ≤ squareHorizon A (j+1) := by
      rw [squareHorizon_succ,pow_two]
      exact Nat.mul_le_mul_right _ hH
    have hq' := hq j
    omega

/-- The common weighted block fits between the lower and upper
return cutoffs at every stage of the square schedule. -/
theorem squareHorizon_mixed_block_room (A S₀ : ℕ) (hA : 65536≤A) (h₀ : S₀≤A)
    (q : ℕ→ℕ) (hq : ∀ i, q i ≤ squareHorizon A (i+1)) (j : ℕ) :
    16*(S₀+∑ i∈Finset.range j,(q i+1)) ≤ squareHorizon A (j+1)/(4*scaleGapMultiplier j) := by
  have h := squareHorizon_earlier_radii A S₀ (by omega) h₀ q hq j
  have hb : 16*(S₀+∑ i∈Finset.range j,(q i+1)) ≤ 32*squareHorizon A j := by omega
  exact hb.trans (squareHorizon_return_lower A j hA)

#print axioms scaleGap_ratio_bound
#print axioms scaleGap_ratios_fit
#print axioms squareHorizon_earlier_radii
#print axioms squareHorizon_mixed_block_room

end
end AutonomousStrange.BaseProjective
