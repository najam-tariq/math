import Witness.LanfordActualHyperbolicity

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Solve the residual equation on the stable hyperplane by
an absolutely summable series of rescaled iterates. Bounds
on powers, rather than the norm of a single step, suffice. -/
theorem stable_residual_solution_of_power_decay
    {A : X→L[ℝ] X} {ell : X→L[ℝ] ℝ} {r C lam : ℝ}
    (hr : 0≤r) (hC : 0≤C)
    (hL : ∀ w, ell (A w)=lam*ell w)
    (hPow : ∀ w, ell w=0 → ∀ n : ℕ, ‖(A^[n]) w‖≤C*r^n*‖w‖)
    {μ : ℝ} (hμ : r < |μ|) {w : X} (hw : ell w=0) :
    ∃ v : X, ell v=0 ∧ μ • v-A v=w := by
  have hμp : 0 < |μ| := lt_of_le_of_lt hr hμ
  have hμ0 : μ≠0 := abs_pos.mp hμp
  let t : ℝ := r / |μ|
  have ht0 : 0≤t := div_nonneg hr hμp.le
  have ht1 : t<1 := (div_lt_one hμp).mpr hμ
  let B := μ⁻¹ • A
  let g := fun n : ℕ => (B^[n]) w
  have hG (n : ℕ) : g n=(μ⁻¹)^n • (A^[n]) w := by
    induction n with
    | zero => simp [g]
    | succ n ih =>
      change (B^[n+1]) w=(μ⁻¹)^(n+1) • (A^[n+1]) w
      rw [Function.iterate_succ_apply']
      change B (g n)=(μ⁻¹)^(n+1) • (A^[n+1]) w
      rw [ih]
      change μ⁻¹ • A ((μ⁻¹)^n • (A^[n]) w)=_
      rw [map_smul,smul_smul,Function.iterate_succ_apply',pow_succ,mul_comm μ⁻¹]
  have hGS (n : ℕ) : g (n+1)=B (g n) := Function.iterate_succ_apply' _ _ _
  have hBound (n : ℕ) : ‖g n‖≤t^n*(C*‖w‖) := by
    rw [hG,norm_smul,Real.norm_eq_abs,abs_pow,abs_inv]
    calc
      _ ≤ (|μ|⁻¹)^n*(C*r^n*‖w‖) :=
        mul_le_mul_of_nonneg_left (hPow w hw n) (by positivity)
      _ = t^n*(C*‖w‖) := by dsimp [t]; rw [div_pow,inv_pow]; ring
  have hNorm : Summable (fun n : ℕ => ‖g n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hBound
      ((summable_geometric_of_lt_one ht0 ht1).mul_right (C*‖w‖))
  have hSum := hNorm.of_norm
  let s := ∑' n, g n
  have h₀ : g 0=w := rfl
  have hBsum : B s=∑' n, g (n+1) := by
    rw [show s=∑' n, g n from rfl,B.map_tsum hSum]
    simp_rw [hGS]
  have hs : s=w+B s := by
    simpa only [←hBsum,h₀] using hSum.tsum_eq_zero_add
  have hZ (n : ℕ) : ell (g n)=0 := by
    induction n with
    | zero => exact hw
    | succ n ih =>
      rw [hGS]
      change ell (μ⁻¹ • A (g n))=0
      rw [map_smul,hL,ih,mul_zero,smul_zero]
  refine ⟨μ⁻¹ • s,?_,?_⟩
  · rw [map_smul,show s=∑' n, g n from rfl,ell.map_tsum hSum]
    simp only [hZ,tsum_zero,smul_zero]
  · rw [smul_smul,mul_inv_cancel₀ hμ0,one_smul,map_smul]
    change s-B s=w
    exact sub_eq_of_eq_add hs

/-- All coefficient right-hand sides are attained away
from the expanding eigenvalue. At the expanding eigenvalue
exactly the stable coefficient directions are attained. -/
theorem residual_coefficient_range_of_power_decay
    {A : X→L[ℝ] X} {ell : X→L[ℝ] ℝ} {e : X}
    {r C lam : ℝ} (hr : 0≤r) (hC : 0≤C)
    (he : ell e=1) (hAe : A e=lam • e) (hL : ∀ w, ell (A w)=lam*ell w)
    (hPow : ∀ w, ell w=0 → ∀ n : ℕ, ‖(A^[n]) w‖≤C*r^n*‖w‖)
    {μ : ℝ} (hμ : r < |μ|) (w : X) :
    (∃ v, μ • v-A v=w) ↔ (μ=lam → ell w=0) := by
  constructor
  · rintro ⟨v,hv⟩ rfl
    have heq := congrArg ell hv
    rw [map_sub,map_smul,hL,smul_eq_mul,sub_self] at heq
    exact heq.symm
  · intro hh
    by_cases hμl : μ=lam
    · exact (stable_residual_solution_of_power_decay hr hC hL hPow hμ (hh hμl)).imp fun _ h => h.2
    let w₀ := w-(ell w) • e
    have hw₀ : ell w₀=0 := by
      change ell (w-(ell w) • e)=0
      rw [map_sub,map_smul,he,smul_eq_mul,mul_one,sub_self]
    obtain ⟨v,_,hv⟩ := stable_residual_solution_of_power_decay hr hC hL hPow hμ hw₀
    let c := ell w/(μ-lam)
    have hc : (μ-lam)*c=ell w := by
      change (μ-lam)*(ell w/(μ-lam))=ell w
      field_simp [sub_ne_zero.mpr hμl]
    refine ⟨v+c • e,?_⟩
    have hs : μ • (c • e)-A (c • e)=(ell w) • e := by
      rw [map_smul,hAe,smul_smul,smul_smul,←sub_smul]
      rw [show μ*c-c*lam=(μ-lam)*c by ring,hc]
    calc
      μ • (v+c • e)-A (v+c • e)=(μ • v-A v)+(μ • (c • e)-A (c • e)) := by
        rw [smul_add,map_add]
        abel
      _ = w := by rw [hv,hs]; exact sub_add_cancel _ _

#print axioms stable_residual_solution_of_power_decay
#print axioms residual_coefficient_range_of_power_decay
end
end FeigenbaumTangency
