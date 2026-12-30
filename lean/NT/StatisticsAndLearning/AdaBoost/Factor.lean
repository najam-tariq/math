import Mathlib

open Filter Finset Real
open scoped BigOperators Topology

namespace Breiman

noncomputable def pStar : ℝ := (3-Real.sqrt 5)/4
noncomputable def c : ℝ := (Real.sqrt 5-1)/2

theorem pStar_range : (3/16 : ℝ) < pStar ∧ pStar < 1/5 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hpos := Real.sqrt_nonneg 5
  have hl : (11/5 : ℝ) < Real.sqrt 5 := by
    by_contra! h
    nlinarith [sq_nonneg (Real.sqrt 5),mul_le_mul h h hpos (by norm_num)]
  have hu : Real.sqrt 5 < (9/4 : ℝ) := by
    by_contra! h
    nlinarith [mul_le_mul h h (by norm_num) hpos]
  unfold pStar
  constructor <;> linarith

theorem c_range : (1/2 : ℝ) < c ∧ c < 2/3 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg 5
  have hlo : (2 : ℝ) < Real.sqrt 5 := by
    by_contra! h
    nlinarith [mul_le_mul h h hn (by norm_num)]
  have hhi : Real.sqrt 5 < (7/3 : ℝ) := by
    by_contra! h
    nlinarith [mul_le_mul h h (by norm_num) hn]
  unfold c
  constructor <;> linarith

theorem c_id : c = 1-2*pStar := by unfold c pStar; ring

theorem pStar_fixed : pStar * (2*(1-pStar)) = 1/2-pStar := by
  unfold pStar
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  nlinarith [hs]

theorem c_id_mul : c * (2*(1-pStar)) = 1 := by
  rw [c_id]
  linarith [pStar_fixed]

/-- The ratio of the error deficit to the spectator mass, and the mass. -/
noncomputable def pairSeq : ℕ → ℝ × ℝ
  | 0 => (8*pStar-1,1/8)
  | n+1 =>
    let (r,d) := pairSeq n
    (1-c*r, d/(2*(1-(pStar-r*d))))

noncomputable def ratio (n : ℕ) : ℝ := (pairSeq n).1
noncomputable def spectator (n : ℕ) : ℝ := (pairSeq n).2
noncomputable def localError (n : ℕ) : ℝ := pStar-ratio n * spectator n
noncomputable def scale (n : ℕ) : ℝ := 2*(1-localError n)
noncomputable def middle (n : ℕ) : ℝ := 1/2-spectator n-localError n

@[simp] theorem spectator_zero : spectator 0 = 1/8 := rfl
@[simp] theorem localError_zero : localError 0 = 1/8 := by
  change pStar-(8*pStar-1)*(1/8) = 1/8
  ring
theorem ratio_step (n : ℕ) : ratio (n+1) = 1-c*ratio n := rfl
theorem spectator_step (n : ℕ) : spectator (n+1) = spectator n/scale n := rfl

theorem ratio_range (n : ℕ) : (1/2 : ℝ) < ratio n ∧ ratio n < 3/4 := by
  induction n with
  | zero =>
    change (1/2 : ℝ) < 8*pStar-1 ∧ 8*pStar-1 < 3/4
    constructor <;> linarith [pStar_range.1,pStar_range.2]
  | succ n ih =>
    rw [ratio_step]
    have hl : (1/2 : ℝ)*(1/2) < c*ratio n :=
      mul_lt_mul' c_range.1.le ih.1 (by norm_num) (by linarith [c_range.1])
    have hh : c*ratio n < (2/3 : ℝ)*(3/4) :=
      mul_lt_mul'' c_range.2 ih.2 (by linarith [c_range.1]) (by linarith [ih.1])
    constructor <;> linarith

theorem spectator_range (n : ℕ) : 0 < spectator n ∧ spectator n ≤ 1/8 := by
  induction n with
  | zero => rw [spectator_zero]; norm_num
  | succ n ih =>
    have hc : 0 < c := by linarith [c_range.1]
    have he : localError n < pStar :=
      sub_lt_self _ (mul_pos (by linarith [(ratio_range n).1]) ih.1)
    have hs : 1 < scale n := by unfold scale; linarith [pStar_range.2]
    rw [spectator_step]
    refine ⟨div_pos ih.1 (by linarith),?_⟩
    calc
      _ ≤ spectator n := div_le_self ih.1.le hs.le
      _ ≤ _ := ih.2

theorem error_bound (n : ℕ) : 0 < localError n ∧ localError n < pStar := by
  have hd := spectator_range n
  have hr := ratio_range n
  have hp : 0 < ratio n*spectator n := mul_pos (by linarith [hr.1]) hd.1
  have hh : ratio n*spectator n ≤ (3/4 : ℝ)*(1/8) :=
    mul_le_mul hr.2.le hd.2 hd.1.le (by norm_num)
  unfold localError
  constructor <;> linarith [pStar_range.1]

theorem scale_gt_one (n : ℕ) : 1 < scale n := by
  unfold scale
  linarith [(error_bound n).2,pStar_range.2]

theorem scale_pos (n : ℕ) : 0 < scale n := zero_lt_one.trans (scale_gt_one n)

theorem mass_order (n : ℕ) : localError n < middle n ∧ middle n < 1/2 := by
  have hr := ratio_range n
  have hd := spectator_range n
  have he := error_bound n
  constructor
  · unfold middle localError
    have hh := mul_nonneg (show 0 ≤ 2*ratio n-1 by linarith [hr.1]) hd.1.le
    nlinarith only [hh,pStar_range.2]
  · unfold middle
    linarith [hd.1,he.1]

theorem spectator_contracts (n : ℕ) : spectator (n+1) ≤ c * spectator n := by
  rw [spectator_step, div_le_iff₀ (scale_pos n)]
  have hq : 2*(1-pStar) ≤ scale n := by unfold scale; linarith [(error_bound n).2]
  have hp : 1 ≤ c*scale n := by
    rw [← c_id_mul]
    exact mul_le_mul_of_nonneg_left hq (by linarith [c_range.1])
  have h := mul_le_mul_of_nonneg_right hp (spectator_range n).1.le
  nlinarith only [h]

theorem spectator_strictAnti : StrictAnti spectator := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact (spectator_contracts n).trans_lt (by
    have hd := (spectator_range n).1
    nlinarith only [mul_pos (show 0 < 1-c by linarith [c_range.2]) hd])

theorem localError_step (n : ℕ) : localError (n+1) = middle n/scale n := by
  have hs := (scale_pos n).ne'
  change pStar-ratio (n+1)*spectator (n+1) = _
  rw [ratio_step,spectator_step]
  apply (eq_div_iff hs).mpr
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hs]
  unfold scale middle localError
  rw [c_id]
  linear_combination pStar_fixed

theorem middle_step (n : ℕ) : middle (n+1) = (1/2)/scale n := by
  unfold middle
  rw [localError_step,spectator_step]
  have h := (scale_pos n).ne'
  field_simp [h]
  unfold scale middle
  ring

theorem error_strictMono : StrictMono localError := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := spectator_contracts n
  have hd := spectator_range n
  have hr := ratio_range n
  have hr' := ratio_range (n+1)
  have hc := c_range
  have hle : spectator (n+1) ≤ (2/3 : ℝ)*spectator n :=
    h.trans (mul_le_mul_of_nonneg_right hc.2.le hd.1.le)
  have h1 : ratio (n+1)*spectator (n+1) ≤ (3/4 : ℝ)*((2/3 : ℝ)*spectator n) :=
    mul_le_mul hr'.2.le hle (spectator_range (n+1)).1.le (by norm_num)
  have h2 : (1/2 : ℝ)*spectator n < ratio n*spectator n :=
    mul_lt_mul_of_pos_right hr.1 hd.1
  unfold localError
  linarith

theorem spectator_geometric (n : ℕ) : spectator n ≤ c^n * (1/8 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ c*spectator n := spectator_contracts n
      _ ≤ c*(c^n*(1/8)) := mul_le_mul_of_nonneg_left ih (by linarith [c_range.1])
      _ = _ := by rw [pow_succ]; ring

theorem spectator_tendsto : Tendsto spectator atTop (𝓝 0) := by
  have hc : |c| < 1 := by rw [abs_of_nonneg (by linarith [c_range.1])]; linarith [c_range.2]
  have hh : Tendsto (fun n : ℕ => c^n*(1/8 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc).mul_const (1/8 : ℝ)
  exact squeeze_zero (fun n => (spectator_range n).1.le) spectator_geometric hh

theorem error_tendsto : Tendsto localError atTop (𝓝 pStar) := by
  have h₁ (n : ℕ) : ratio n ≤ 1 := by linarith [(ratio_range n).2]
  have hp (n : ℕ) : 0 ≤ ratio n := by linarith [(ratio_range n).1]
  have hh : Tendsto (fun n => ratio n*spectator n) atTop (𝓝 0) :=
    squeeze_zero (fun n => mul_nonneg (hp n) (spectator_range n).1.le)
      (fun n => by simpa using mul_le_mul_of_nonneg_right (h₁ n) (spectator_range n).1.le)
      spectator_tendsto
  have hc : Tendsto (fun _ : ℕ => pStar) atTop (𝓝 pStar) := tendsto_const_nhds
  simpa [localError] using hc.sub hh

#print axioms localError_step
#print axioms error_strictMono
#print axioms error_tendsto

end Breiman
