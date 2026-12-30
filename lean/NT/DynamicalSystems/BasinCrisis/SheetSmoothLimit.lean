import NT.DynamicalSystems.BasinCrisis.SheetJetInterpolation
import Mathlib.Analysis.Calculus.SmoothSeries

namespace BasinCrisis

open Set Filter Finset
open scoped Topology BigOperators
open scoped Topology BigOperators

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiate the geometric differences at half their exponent,
using the uniform bound one order higher. -/
theorem sheet_geometric_jet_step {q C M : ℝ} {p : ℕ}
    (hq : 0 < q) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {f : ℕ→E→F} {D : ℕ→E→E→L[ℝ] F} {DD : ℕ→E→E→L[ℝ] (E→L[ℝ] F)}
    (hD : ∀ n x, HasFDerivAt (f n) (D n x) x)
    (hDD : ∀ n x, HasFDerivAt (D n) (DD n x) x)
    (hB : ∀ n x, ‖DD n x‖ ≤ M)
    (h : ∀ n x, ‖f (n+1) x-f n x‖ ≤ C*q^(2*p*n)) :
    ∀ n x, ‖D (n+1) x-D n x‖ ≤ (2*C+2*M)*q^(p*n) := by
  have hLip (n : ℕ) (x y : E) : ‖D n x-D n y‖ ≤ M*‖x-y‖ :=
    (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hDD n z).hasFDerivWithinAt) (fun z _ => hB n z) (mem_univ y) (mem_univ x)
  intro n x
  let r := q^(p*n)
  have hr : 0 < r := pow_pos hq _
  have hZ (z : E) : ‖f (n+1) z-f n z‖ ≤ C*r^2 := by
    have hh := h n z
    rwa [show 2*p*n=(p*n)*2 by ring, pow_mul] at hh
  have hL (y z : E) :
      ‖(D (n+1) y-D n y)-(D (n+1) z-D n z)‖ ≤ (2*M)*‖y-z‖ := by
    rw [show D (n+1) y-D n y-(D (n+1) z-D n z) = (D (n+1) y-D (n+1) z)-(D n y-D n z) by abel]
    exact ((norm_sub_le _ _).trans (add_le_add (hLip (n+1) y z) (hLip n y z))).trans_eq (by ring)
  have hh := sheet_jet_interpolate (fun y => (hD (n+1) y).sub (hD n y)) hZ hL
    (mul_nonneg (by norm_num) hM) hr x
  apply hh.trans_eq
  field_simp
  <;> ring

section Complete

variable [CompleteSpace F]

/-- When the differences and their derivatives have summable
uniform bounds, the limit of a sequence has the derivative
represented by the telescoping derivative series. -/
theorem sheet_hasFDerivAt_telescope {f : ℕ→E→F} {D : ℕ→E→E→L[ℝ] F}
    {g : E→F} {a b : ℕ→ℝ}
    (ha : Summable a) (hb : Summable b)
    (hD : ∀ n x, HasFDerivAt (f n) (D n x) x)
    (hA : ∀ n x, ‖f (n+1) x-f n x‖ ≤ a n)
    (hB : ∀ n x, ‖D (n+1) x-D n x‖ ≤ b n)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    (∀ x, HasFDerivAt g (D 0 x+∑' n, (D (n+1) x-D n x)) x) ∧
      ∀ x, Tendsto (fun n => D n x) atTop (𝓝 (D 0 x+∑' n, (D (n+1) x-D n x))) := by
  let v (n : ℕ) (x : E) := f (n+1) x-f n x
  let w (n : ℕ) (x : E) := D (n+1) x-D n x
  have hv (x : E) : Summable (fun n => v n x) := ha.of_norm_bounded (fun n => hA n x)
  have hw (x : E) : Summable (fun n => w n x) := hb.of_norm_bounded (fun n => hB n x)
  have hEq (x : E) : g x=f 0 x+∑' n, v n x := by
    have hSum := (hv x).hasSum.tendsto_sum_nat.const_add (f 0 x)
    have hT (n : ℕ) : f 0 x+(∑ j ∈ range n, v j x)=f n x := by
      change f 0 x+(∑ j ∈ range n, (f (j+1) x-f j x))=f n x
      rw [sum_range_sub (fun j => f j x)]
      abel
    exact tendsto_nhds_unique (hlim x) (hSum.congr (fun n => hT n))
  have hFun : g = fun x => f 0 x+∑' n, v n x := funext hEq
  constructor
  · intro x
    rw [hFun]
    exact (hD 0 x).add (hasFDerivAt_tsum hb (fun n y => (hD (n+1) y).sub (hD n y)) hB (hv 0) x)
  · intro x
    have hT (n : ℕ) : D 0 x+(∑ j ∈ range n, w j x)=D n x := by
      change D 0 x+(∑ j ∈ range n, (D (j+1) x-D j x))=D n x
      rw [sum_range_sub (fun j => D j x)]
      abel
    exact ((hw x).hasSum.tendsto_sum_nat.const_add (D 0 x)).congr (fun n => hT n)

set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxSynthPendingDepth 18 in
set_option maxRecDepth 3500 in
/-- A uniform fourth-derivative bound closes a geometrically
convergent sequence of smooth graphs in the C³ class. The
derivative limits are sums of actual differences of the
successive jets, not separately chosen jets. -/
theorem sheet_contDiff_three_limit_geometric
    {q C M : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {f : ℕ→E→F}
    {J₁ : ℕ→E→E→L[ℝ] F}
    {J₂ : ℕ→E→E→L[ℝ] (E→L[ℝ] F)}
    {J₃ : ℕ→E→E→L[ℝ] (E→L[ℝ] (E→L[ℝ] F))}
    {J₄ : ℕ→E→E→L[ℝ] (E→L[ℝ] (E→L[ℝ] (E→L[ℝ] F)))}
    (h₁ : ∀ n x, HasFDerivAt (f n) (J₁ n x) x)
    (h₂ : ∀ n x, HasFDerivAt (J₁ n) (J₂ n x) x)
    (h₃ : ∀ n x, HasFDerivAt (J₂ n) (J₃ n x) x)
    (h₄ : ∀ n x, HasFDerivAt (J₃ n) (J₄ n x) x)
    (hB₂ : ∀ n x, ‖J₂ n x‖ ≤ M) (hB₃ : ∀ n x, ‖J₃ n x‖ ≤ M)
    (hB₄ : ∀ n x, ‖J₄ n x‖ ≤ M)
    (hStep : ∀ n x, ‖f (n+1) x-f n x‖ ≤ C*q^(8*n))
    {g : E→F} (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    ContDiff ℝ 3 g ∧
    (∀ x, Tendsto (fun n => J₁ n x) atTop (𝓝 (fderiv ℝ g x))) ∧
    (∀ x, Tendsto (fun n => J₂ n x) atTop (𝓝 (fderiv ℝ (fderiv ℝ g) x))) ∧
    (∀ x, Tendsto (fun n => J₃ n x) atTop (𝓝 (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x))) := by
  let C₁ := 2*C+2*M
  let C₂ := 2*C₁+2*M
  let C₃ := 2*C₂+2*M
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hStep₁ : ∀ n x, ‖J₁ (n+1) x-J₁ n x‖ ≤ C₁*q^(4*n) :=
    sheet_geometric_jet_step (p:=4) hq hC hM h₁ h₂ hB₂ hStep
  have hStep₂ : ∀ n x, ‖J₂ (n+1) x-J₂ n x‖ ≤ C₂*q^(2*n) :=
    sheet_geometric_jet_step (p:=2) hq hC₁ hM h₂ h₃ hB₃ hStep₁
  have hStep₃ : ∀ n x, ‖J₃ (n+1) x-J₃ n x‖ ≤ C₃*q^n := by
    simpa only [one_mul] using sheet_geometric_jet_step (p:=1) hq hC₂ hM h₃ h₄ hB₄ hStep₂
  have ss (k : ℕ) (hk : 0 < k) (D : ℝ) : Summable (fun n : ℕ => D*q^(k*n)) := by
    have hh : ‖q^k‖ < 1 := by rw [Real.norm_of_nonneg (pow_nonneg hq.le _)]; exact pow_lt_one₀ hq.le hq₁ hk.ne'
    simpa only [pow_mul] using (summable_geometric_of_norm_lt_one hh).mul_left D
  have a₀ := ss 8 (by decide) C
  have a₁ := ss 4 (by decide) C₁
  have a₂ := ss 2 (by decide) C₂
  have a₃ : Summable (fun n : ℕ => C₃*q^n) := by simpa only [one_mul] using ss 1 (by decide) C₃
  let g₁ (x : E) := J₁ 0 x+∑' n, (J₁ (n+1) x-J₁ n x)
  let g₂ (x : E) := J₂ 0 x+∑' n, (J₂ (n+1) x-J₂ n x)
  let g₃ (x : E) := J₃ 0 x+∑' n, (J₃ (n+1) x-J₃ n x)
  have ⟨hd₀,ht₁⟩ := sheet_hasFDerivAt_telescope a₀ a₁ h₁ hStep hStep₁ hlim
  have ⟨hd₁,ht₂⟩ := sheet_hasFDerivAt_telescope a₁ a₂ h₂ hStep₁ hStep₂ ht₁
  have ⟨hd₂,ht₃⟩ := sheet_hasFDerivAt_telescope a₂ a₃ h₃ hStep₂ hStep₃ ht₂
  have hCont₃ : Continuous g₃ :=
    (continuous_iff_continuousAt.mpr fun x => (h₄ 0 x).continuousAt).add
      (continuous_tsum (fun n => continuous_iff_continuousAt.mpr fun x =>
        ((h₄ (n+1) x).sub (h₄ n x)).continuousAt) a₃ hStep₃)
  have e₀ : fderiv ℝ g = g₁ := funext (fun x => (hd₀ x).fderiv)
  have e₁ : fderiv ℝ g₁ = g₂ := funext (fun x => (hd₁ x).fderiv)
  have e₂ : fderiv ℝ g₂ = g₃ := funext (fun x => (hd₂ x).fderiv)
  have hC₂' : ContDiff ℝ 1 g₂ := by
    rw [contDiff_one_iff_fderiv,e₂]
    exact ⟨fun x => (hd₂ x).differentiableAt,hCont₃⟩
  have hC₁' : ContDiff ℝ 2 g₁ := by
    change ContDiff ℝ (1+1) g₁
    rw [contDiff_succ_iff_fderiv,e₁]
    exact ⟨fun x => (hd₁ x).differentiableAt,by simp,hC₂'⟩
  have hCg : ContDiff ℝ 3 g := by
    change ContDiff ℝ (2+1) g
    rw [contDiff_succ_iff_fderiv,e₀]
    exact ⟨fun x => (hd₀ x).differentiableAt,by simp,hC₁'⟩
  refine ⟨hCg,?_,?_,?_⟩
  · simpa only [e₀] using ht₁
  · simpa only [e₀,e₁] using ht₂
  · simpa only [e₀,e₁,e₂] using ht₃

end Complete

end

#print axioms sheet_geometric_jet_step
#print axioms sheet_contDiff_three_limit_geometric

end BasinCrisis
