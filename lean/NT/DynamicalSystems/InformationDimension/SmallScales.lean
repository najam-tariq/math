import NT.DynamicalSystems.InformationDimension.Conjecture4

open Set Filter Real
open scoped Topology ENNReal

namespace FOY
noncomputable section

def fourthRoot (x : ℝ) := sqrt (sqrt x)

theorem fourthRoot_nonneg (x : ℝ) : 0≤fourthRoot x := sqrt_nonneg _

theorem fourthRoot_pow_four {x : ℝ} (hx : 0≤x) : (fourthRoot x)^4=x := by
  rw [show (fourthRoot x)^4=((fourthRoot x)^2)^2 by ring,fourthRoot,
    sq_sqrt (sqrt_nonneg _),sq_sqrt hx]

namespace Strips

variable (B : Strips)

/-- The growing-window failure holds at every sufficiently small positive
mesh, not merely on a selected sequence of meshes. -/
theorem annular_grid_failure_all_small {C : ℝ} (hC : 1≤C) (hGap : sqrt 2≤B.gap*C)
    (hd : 0≤B.param.d) (hK : B.param.K≠0) (hΓ : B.param.cubic≠0) :
    ∃ ε₀ D c W : ℝ, 0<ε₀ ∧ 0<D ∧ 0<c ∧ 0≤W ∧
    ∀ ε : ℝ, 0<ε → ε<ε₀ → ∃ a b : ℝ, b-a=D ∧
      (∀ y∈Icc a b, (y-B.lawMean ε)^2 / B.lawVariance ε≤W*sqrt (log (1/ε))) ∧
      exp (c*fourthRoot (log (1/ε))) ≤
        (B.informationLaw ε (Icc a b)).toReal / normalMass (B.lawMean ε) (B.lawVariance ε) a b := by
  have hC' : 0<C := zero_lt_one.trans_le hC
  obtain ⟨L,c,W,hL,hc,hG⟩ := B.annular_grid_gaussian_failure hC hGap hd hK hΓ
  obtain ⟨R,hR⟩ := eventually_atTop.mp hG
  let N := max 1 (max R (fourthRoot (log C)))
  have hN : 1≤N := le_max_left _ _
  have hN₀ : 0≤N := (by norm_num : (0:ℝ)≤1).trans hN
  have hNR : R≤N := (le_max_left _ _).trans (le_max_right _ _)
  have hNC : log C≤N^4 := by
    rw [← fourthRoot_pow_four (log_nonneg hC)]
    exact pow_le_pow_left₀ (fourthRoot_nonneg _) ((le_max_right _ _).trans (le_max_right _ _)) 4
  have hlog : 0≤log (3*sqrt 2) := by
    apply log_nonneg
    have h : (1:ℝ) ≤ sqrt 2 := by norm_num
    linarith only [h]
  refine ⟨comparisonEps C N,L+log (3*sqrt 2),c/2,max W 0,
    comparisonEps_pos hC' _, add_pos_of_pos_of_nonneg hL hlog,by positivity,le_max_right _ _,?_⟩
  intro ε hε hε₀
  let t := stoppedScale C ε
  have hLt : N^4 < t := by
    have h₁ : C*ε < exp (-(N^4)) := by
      have h₂ := (lt_div_iff₀ hC').mp hε₀
      simpa [comparisonEps,mul_comm] using h₂
    have hh := log_lt_log (mul_pos hC' hε) h₁
    rw [log_exp] at hh
    unfold t stoppedScale
    rw [log_div one_ne_zero (mul_pos hC' hε).ne',log_one,zero_sub]
    linarith only [hh]
  have ht : 0<t := (pow_nonneg hN₀ _).trans_lt hLt
  let r := fourthRoot t
  have hr₀ : 0≤r := fourthRoot_nonneg _
  have hr : r^4=t := fourthRoot_pow_four ht.le
  have hNr : N≤r := by
    by_contra! hb
    rw [← hr] at hLt
    exact (not_lt_of_ge (pow_le_pow_left₀ hr₀ hb.le 4)) hLt
  have hscale : comparisonEps C r=ε := by
    rw [comparisonEps,hr]
    change exp (-stoppedScale C ε)/C=ε
    rw [stoppedScale_exp hC' hε]
    field_simp
  have hs := hR r (hNR.trans hNr)
  let a := B.rareLower C r
  let b := B.rareUpper C L r
  have hlength : b-a=L+log (3*sqrt 2) := by
    dsimp [a,b,rareLower,rareUpper]
    ring
  have hεlog : log (1/ε)=r^4+log C := by
    rw [← hscale,comparisonEps_log hC']
  have hr2 : r^2 ≤ sqrt (log (1/ε)) := by
    rw [hεlog,le_sqrt (sq_nonneg _) (add_nonneg (pow_nonneg hr₀ _) (log_nonneg hC))]
    nlinarith only [log_nonneg hC]
  have hRoot : fourthRoot (log (1/ε))≤2*r := by
    have hL : 0≤log (1/ε) := by
      rw [hεlog]
      exact add_nonneg (pow_nonneg hr₀ _) (log_nonneg hC)
    by_contra! h
    have hp := pow_lt_pow_left₀ h (mul_nonneg (by norm_num) hr₀) (by decide : 4≠0)
    rw [fourthRoot_pow_four hL,hεlog] at hp
    have hCbound := hNC.trans (pow_le_pow_left₀ hN₀ hNr 4)
    nlinarith only [hp,hCbound,pow_nonneg hr₀ 4]
  change (∀ y∈Icc a b, (y-B.lawMean (comparisonEps C r))^2/
    B.lawVariance (comparisonEps C r) ≤ W*r^2) ∧
    exp (c*r)≤(B.informationLaw (comparisonEps C r) (Icc a b)).toReal/
    normalMass (B.lawMean (comparisonEps C r)) (B.lawVariance (comparisonEps C r)) a b at hs
  rw [hscale] at hs
  refine ⟨a,b,hlength,fun y hy => (hs.1 y hy).trans ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hr2 (le_max_right _ _))
  · apply (exp_le_exp.mpr ?_).trans hs.2
    have hh := mul_le_mul_of_nonneg_left hRoot (show 0≤c/2 by positivity)
    nlinarith only [hh]

#print axioms annular_grid_failure_all_small

end Strips
end
end FOY
