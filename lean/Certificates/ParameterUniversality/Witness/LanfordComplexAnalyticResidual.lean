import Witness.LanfordComplexPair
import Witness.LanfordAnalyticResidual

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Solve a complex residual on two copies of the stable
space by summing the stable real powers times complex
scalar powers. The scalar norm loss is uniform in the
power, rather than charged at every step. -/
theorem complex_pair_stable_residual_solution
    {A : X→L[ℝ] X} {ell : X→L[ℝ] ℝ} {r C : ℝ} (hr : 0≤r)
    (hC : 0≤C) (hp : ∀ v, ell v=0 → ∀ n : ℕ, ‖(A^[n]) v‖≤C*r^n*‖v‖)
    {z : ℂ} (hz : r<‖z‖) {w : X×X} (hw₁ : ell w.1=0) (hw₂ : ell w.2=0) :
    ∃ u : X×X, complexPairScale z u-realPairMap A u=w := by
  have hz1 : 0<‖z‖ := lt_of_le_of_lt hr hz
  have hz0 : z≠0 := norm_pos_iff.mp hz1
  let B := (complexPairScale z⁻¹).comp (realPairMap A)
  let g := fun n : ℕ => (B^[n]) w
  have hStep (n : ℕ) : g (n+1)=B (g n) := Function.iterate_succ_apply' _ _ _
  have hForm (n : ℕ) : g n=complexPairScale ((z⁻¹)^n) ((A^[n]) w.1,(A^[n]) w.2) := by
    induction n with
    | zero => simp [g,complexPairScale_one]
    | succ n ih =>
      rw [hStep,ih]
      change complexPairScale z⁻¹ (realPairMap A (complexPairScale ((z⁻¹)^n) ((A^[n]) w.1,(A^[n]) w.2)))=_
      rw [realPairMap_commutes_scale,←complexPairScale_mul,←pow_succ',realPairMap_apply]
      simp only [Function.iterate_succ_apply']
  let t := r/‖z‖
  have ht0 : 0≤t := div_nonneg hr hz1.le
  have ht1 : t<1 := (div_lt_one hz1).mpr hz
  have hBound (n : ℕ) : ‖g n‖≤t^n*(((3:ℝ)/2)*C*‖w‖) := by
    have hA : ‖((A^[n]) w.1,(A^[n]) w.2)‖≤C*r^n*‖w‖ := by
      rw [Prod.norm_def]
      have hP : 0≤C*r^n := mul_nonneg hC (pow_nonneg hr _)
      exact max_le ((hp w.1 hw₁ n).trans (mul_le_mul_of_nonneg_left (norm_fst_le w) hP))
        ((hp w.2 hw₂ n).trans (mul_le_mul_of_nonneg_left (norm_snd_le w) hP))
    rw [hForm]
    calc
      _ ≤ ((3:ℝ)/2)*‖(z⁻¹)^n‖*‖((A^[n]) w.1,(A^[n]) w.2)‖ :=
        complexPairScale_norm_le _ _
      _ ≤ ((3:ℝ)/2)*‖(z⁻¹)^n‖*(C*r^n*‖w‖) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
      _ = _ := by rw [norm_pow,norm_inv]; dsimp [t]; rw [div_pow,inv_pow]; ring
  have hNorm : Summable (fun n => ‖g n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hBound
    ((summable_geometric_of_lt_one ht0 ht1).mul_right (((3:ℝ)/2)*C*‖w‖))
  have hSum := hNorm.of_norm
  let s := ∑' n, g n
  have hB : B s=∑' n, g (n+1) := by
    rw [show s=∑' n, g n from rfl,B.map_tsum hSum]
    simp_rw [hStep]
  have h0 : g 0=w := rfl
  have hs : s=w+B s := by simpa only [←hB,h0] using hSum.tsum_eq_zero_add
  refine ⟨complexPairScale z⁻¹ s,?_⟩
  rw [complexPairScale_inv_right hz0,realPairMap_commutes_scale]
  exact sub_eq_of_eq_add hs

/-- A pair of real coefficients acting on the two copies
of an expanding vector. -/
def realPairLine (e : X) : ℝ×ℝ→L[ℝ] X×X :=
  realPairMap (ContinuousLinearMap.toSpanSingleton ℝ e)

theorem realPairLine_apply (e : X) (w : ℝ×ℝ) : realPairLine e w=(w.1 • e,w.2 • e) :=
  rfl

/-- Surjectivity of the complex residual on coefficient
pairs away from the expanding eigenvalue. -/
theorem complex_pair_analytic_residual_surjective
    {A : X→L[ℝ] X} {ell : X→L[ℝ] ℝ} {e : X}
    {r C lam : ℝ} (hr : 0≤r) (hC : 0≤C)
    (he : ell e=1) (hAe : A e=lam • e)
    (hp : ∀ v, ell v=0 → ∀ n : ℕ, ‖(A^[n]) v‖≤C*r^n*‖v‖)
    {z : ℂ} (hz : r<‖z‖) (hzl : z≠(lam:ℂ)) :
    Function.Surjective (fun w : X×X => complexPairScale z w-realPairMap A w) := by
  intro w
  let E := realPairLine e
  let y := realPairMap ell w
  let w₀ := w-E y
  have h₁ : ell w₀.1=0 := by
    change ell (w.1-(ell w.1) • e)=0
    rw [map_sub,map_smul,he,smul_eq_mul,mul_one,sub_self]
  have h₂ : ell w₀.2=0 := by
    change ell (w.2-(ell w.2) • e)=0
    rw [map_sub,map_smul,he,smul_eq_mul,mul_one,sub_self]
  obtain ⟨u,hu⟩ := complex_pair_stable_residual_solution hr hC hp hz h₁ h₂
  let z₀ := z-(lam:ℂ)
  have hz₀ : z₀≠0 := sub_ne_zero.mpr hzl
  let v := complexPairScale z₀⁻¹ y
  have hvEig : realPairMap A (E v)=lam • E v := by
    change (A (v.1 • e),A (v.2 • e))=(lam • (v.1 • e),lam • (v.2 • e))
    simp only [map_smul,hAe,smul_smul]
    rw [mul_comm v.1 lam,mul_comm v.2 lam]
  have hv : complexPairScale z (E v)-realPairMap A (E v)=E y := by
    rw [hvEig,←complexPairScale_sub_real]
    change complexPairScale z₀ (realPairMap (ContinuousLinearMap.toSpanSingleton ℝ e) v)=E y
    rw [←realPairMap_commutes_scale,show complexPairScale z₀ v=y from complexPairScale_inv_right hz₀ y]
    rfl
  refine ⟨u+E v,?_⟩
  change complexPairScale z (u+E v)-realPairMap A (u+E v)=w
  rw [map_add,map_add,add_sub_add_comm,hu,hv]
  exact sub_add_cancel _ _

#print axioms complex_pair_stable_residual_solution
#print axioms complex_pair_analytic_residual_surjective
end
end FeigenbaumTangency
