import NT.MetricGeometry.SparseBranches.SparseVertexFold
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Filter
open scoped Topology BigOperators
namespace SparseBranching
noncomputable section

def radius (n : ℕ) : ℝ := (1/2)^n

lemma radius_pos (n : ℕ) : 0<radius n := by unfold radius; positivity

lemma radius_add (n k : ℕ) : radius (n+k)=radius n*radius k := pow_add _ _ _

/-- The sparse branching count is sublinear in the number of
dyadic subdivision stages. -/
theorem sqrt_eventually_le_linear {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,(n.sqrt:ℝ)≤ε*(n:ℝ) := by
  obtain ⟨B,hB⟩ := exists_nat_ge (1/ε)
  filter_upwards [eventually_ge_atTop (B^2)] with n hn
  have hB' : (B:ℝ)≤n.sqrt := by exact_mod_cast Nat.le_sqrt'.mpr hn
  have hcoef : 1≤ε*(n.sqrt:ℝ) := by
    have h := (div_le_iff₀ hε).mp (hB.trans hB')
    nlinarith only [h]
  have hs : (n.sqrt:ℝ)^2≤n := by exact_mod_cast Nat.sqrt_le' n
  calc
    _ = 1*(n.sqrt:ℝ) := (one_mul _).symm
    _ ≤ (ε*(n.sqrt:ℝ))*(n.sqrt:ℝ) := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
    _ = ε*(n.sqrt:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hε.le

/-- After covering by 2^(n+sqrt n) edge fibers of diameter at most
3·2⁻ⁿ, the s-dimensional covering cost tends to zero for s>1. -/
theorem coverBudget_tends_zero {s : ℝ} (hs : 1<s) :
    Tendsto (fun n : ℕ => (3:ℝ)^s*
      Real.exp (Real.log 2*((n.sqrt:ℝ)-(s-1)*(n:ℝ)))) atTop (𝓝 0) := by
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hr : 0<(s-1)/2 := by linarith
  have he := sqrt_eventually_le_linear hr
  have ha : Tendsto (fun n : ℕ => -((s-1)/2*Real.log 2)*(n:ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos hr hl))
  have hb : Tendsto (fun n : ℕ => Real.exp (-((s-1)/2*Real.log 2)*(n:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ha
  apply squeeze_zero' (g:=fun n : ℕ => (3:ℝ)^s*Real.exp (-((s-1)/2*Real.log 2)*(n:ℝ)))
    (Eventually.of_forall fun n => mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.exp_nonneg _))
    (he.mono fun n hn => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hn hl.le])) (Real.rpow_nonneg (by norm_num) s))
  simpa only [mul_zero] using (tendsto_const_nhds (x:=(3:ℝ)^s)).mul hb

/-- Terms in the metric distortion budget; only branch steps can
contribute a nonzero difference between successive levels. -/
noncomputable def distortionTerm (n j : ℕ) : ℝ := by
  classical
  exact if IsBranchStep (n+j) then 2*radius (n+j+1) else 0

noncomputable def distortionBudget (n : ℕ) : ℝ := ∑' j,distortionTerm n j

lemma scale_term (n j : ℕ) : 2*radius (n+j+1)=radius n*radius j := by
  rw [radius_add (n+j) 1,radius_add n j]
  norm_num [radius]
  ring

lemma distortionTerm_nonneg (n j : ℕ) : 0≤distortionTerm n j := by
  classical
  unfold distortionTerm
  split
  · exact mul_nonneg (by norm_num) (radius_pos _).le
  · exact le_rfl

lemma distortionTerm_le (n j : ℕ) : distortionTerm n j≤radius n*radius j := by
  classical
  unfold distortionTerm
  split
  · exact (scale_term n j).le
  · exact mul_nonneg (radius_pos _).le (radius_pos _).le

lemma radius_summable : Summable radius :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma distortionTerm_summable (n : ℕ) : Summable (distortionTerm n) :=
  Summable.of_nonneg_of_le (distortionTerm_nonneg n) (distortionTerm_le n)
    (radius_summable.mul_left (radius n))

theorem distortionBudget_le (n : ℕ) : distortionBudget n≤2*radius n := by
  refine (Summable.tsum_le_tsum (distortionTerm_le n) (distortionTerm_summable n)
    (radius_summable.mul_left (radius n))).trans_eq ?_
  rw [tsum_mul_left]
  have he : (∑' j, radius j)=2 := by
    unfold radius
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [he,mul_comm]

/-- No branch occurs in the gap strictly between successive squares. -/
lemma no_square_between (k n : ℕ) (h₁ : k^2<n+1) (h₂ : n+1<(k+1)^2) :
    ¬IsBranchStep n := by
  rintro ⟨j,_,hj⟩
  have hj₁ : k<j := by
    by_contra! hc
    have hh := Nat.pow_le_pow_left hc 2
    omega
  have hj₂ : j<k+1 := by
    by_contra! hc
    have hh := Nat.pow_le_pow_left hc 2
    omega
  omega

/-- At a square scale k² the next possible branch is (k+1)²,
so the tail after the graph projection is negligible at that scale. -/
theorem next_square_distortion_bound (k : ℕ) :
    distortionBudget (k^2)≤4*radius ((k+1)^2) := by
  let g := (k+1)^2-k^2-1
  have hg : k^2+g+1=(k+1)^2 := by
    have he : (k+1)^2=k^2+(2*k+1) := by ring
    unfold g
    omega
  have hzero (j : ℕ) (hj : j<g) : distortionTerm (k^2) j=0 := by
    classical
    unfold distortionTerm
    rw [if_neg (no_square_between k _ (by omega) (by omega))]
  have hsum : (∑ j∈Finset.range g,distortionTerm (k^2) j)=0 :=
    Finset.sum_eq_zero fun j hj => hzero j (Finset.mem_range.mp hj)
  unfold distortionBudget
  rw [← (distortionTerm_summable (k^2)).sum_add_tsum_nat_add g,hsum,zero_add]
  have he (j : ℕ) : distortionTerm (k^2) (j+g)=distortionTerm (k^2+g) j := by
    classical
    unfold distortionTerm
    rw [show k^2+(j+g)=k^2+g+j by omega]
  simp_rw [he]
  refine (distortionBudget_le (k^2+g)).trans_eq ?_
  rw [← hg,radius_add (k^2+g) 1]
  norm_num [radius]
  ring

theorem distortionRatio_square_tends_zero :
    Tendsto (fun k : ℕ => distortionBudget (k^2)/radius (k^2)) atTop (𝓝 0) := by
  have hsmall : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply squeeze_zero (g:=fun k => 4*radius k)
  · intro k
    exact div_nonneg (tsum_nonneg (distortionTerm_nonneg _)) (radius_pos _).le
  · intro k
    have he : (k+1)^2=k^2+(2*k+1) := by ring
    calc
      _ ≤ 4*radius ((k+1)^2)/radius (k^2) :=
        div_le_div_of_nonneg_right (next_square_distortion_bound k) (radius_pos _).le
      _ = 4*radius (2*k+1) := by
        rw [he,radius_add]
        field_simp [(radius_pos (k^2)).ne']
      _ ≤ 4*radius k := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        unfold radius
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · simpa only [mul_zero] using (tendsto_const_nhds (x:=(4:ℝ))).mul hsmall

#print axioms sqrt_eventually_le_linear
#print axioms coverBudget_tends_zero
#print axioms next_square_distortion_bound
#print axioms distortionRatio_square_tends_zero
end
end SparseBranching
