import NT.RandomGraphs.Analyticity.Midpoint
import NT.RandomGraphs.Analyticity.Kernel

namespace BJR
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {f : ℕ → ℝ → ℝ}

theorem centered_summable (h : ℝ) (hs₁ : Summable (fun i => leafMass i*f i (1+h)))
    (hs₂ : Summable (fun i => leafMass i*f i (1-h)))
    (hs₀ : Summable (fun i => leafMass i*f i 1)) :
    Summable (fun i => leafMass i*centered (f i) h) := by
  have H := ((hs₁.add hs₂).sub (hs₀.mul_left 2)).div_const (h^2)
  convert H using 1
  funext i
  unfold centered
  ring

theorem centered_tsum (h : ℝ) (hs₁ : Summable (fun i => leafMass i*f i (1+h)))
    (hs₂ : Summable (fun i => leafMass i*f i (1-h)))
    (hs₀ : Summable (fun i => leafMass i*f i 1)) :
    centered (fun x => ∑' i,leafMass i*f i x) h = ∑' i,leafMass i*centered (f i) h := by
  have H (i : ℕ) : leafMass i*centered (f i) h =
      (leafMass i*f i (1+h)+leafMass i*f i (1-h)-2*(leafMass i*f i 1))/h^2 := by
    unfold centered
    ring
  simp_rw [H]
  rw [tsum_div_const,Summable.tsum_sub (hs₁.add hs₂) (hs₀.mul_left 2),
    Summable.tsum_add hs₁ hs₂,tsum_mul_left]
  rfl

theorem centered_combine (g f : ℝ → ℝ) (h : ℝ) :
    centered (fun x => (1/2)*g x+f x) h = (1/2)*centered g h+centered f h := by
  unfold centered
  ring

theorem series_centered_lower (h L : ℝ) (hi : ∀ i, -L≤centered (f i) h)
    (hs : Summable (fun i => leafMass i*centered (f i) h)) (i : ℕ) :
    leafMass i*(centered (f i) h + L) - L/2 ≤ ∑' j,leafMass j*centered (f j) h := by
  have H := hs.add (leaf_summable.mul_right L)
  have hS : Summable (fun j => leafMass j*(centered (f j) h + L)) := by
    simpa only [mul_add] using H
  have hT := hS.le_tsum i (fun j _ => mul_nonneg (leafMass_pos j).le
    (by linarith only [hi j]))
  have hEq : (∑' j,leafMass j*(centered (f j) h + L)) =
      (∑' j,leafMass j*centered (f j) h) + L/2 := by
    simp_rw [mul_add]
    rw [Summable.tsum_add hs (leaf_summable.mul_right L),tsum_mul_right,leaf_sum]
    ring
  linarith only [hT,hEq]

theorem mass_root_ratio (i : ℕ) : leafMass i / Real.sqrt (bridge i) = (2:ℝ)^(i+4) := by
  rw [root_bridge,leafMass]
  have he : 2*i+6 = (i+2)+(i+4) := by omega
  rw [he,pow_add (1/2:ℝ) (i+2) (i+4),mul_comm ((1/2:ℝ)^(i+2)),div_mul_cancel_right₀ (pow_ne_zero _ (by norm_num : (1/2:ℝ)≠0))]
  rw [one_div,← inv_pow]
  norm_num

theorem mass_root_ratio_unbounded (M : ℝ) :
    ∃ i : ℕ, M < leafMass i / Real.sqrt (bridge i) := by
  obtain ⟨i,hi⟩ := exists_nat_gt M
  refine ⟨i,hi.trans_le ?_⟩
  rw [mass_root_ratio]
  have ht : i+4≤2^(i+4) := Nat.lt_two_pow_self.le
  have he : (i+4:ℝ)≤(2:ℝ)^(i+4) := by exact_mod_cast ht
  linarith only [he]

end
end BJR
