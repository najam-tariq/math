import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace GaoHan

open Filter Set Metric Finset
open scoped Topology ENNReal BigOperators ContDiff

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Each point is at positive distance from every other visit, with a
bound allowed to depend on the visit. -/
def isolatedVisits (p : ℕ → V) : Prop :=
  ∀ n, ∃ r : ℝ, 0<r ∧ ∀ m, m≠n → r≤dist (p m) (p n)

private theorem one_bump (p : ℕ→V) (hunit : ∀ n, ‖p n‖=1)
    (hiso : isolatedVisits p) (n : ℕ) :
    ∃ g : V→ℝ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ (∀ x,0≤g x) ∧
      g 0=0 ∧ g (p n)=1 ∧ ∀ m, m≠n → g (p m)=0 := by
  obtain ⟨r,hr,hsep⟩ := hiso n
  let ρ : ℝ := min r (1/2)
  have hρ : 0<ρ := lt_min hr (by norm_num)
  obtain ⟨g,hg,hs,hcd,hrange,hpeak⟩ :=
    exists_contDiff_tsupport_subset (n:=⊤) (ball_mem_nhds (p n) hρ)
  refine ⟨g,hs,hcd,fun x => (hrange (mem_range_self x)).1, ?_,hpeak,?_⟩
  · by_contra h
    have hh := hg (subset_tsupport _ h)
    rw [mem_ball,dist_zero_left,hunit] at hh
    exact (not_lt_of_ge (show ρ≤1 from (min_le_right _ _).trans (by norm_num))) hh
  · intro m hmn
    by_contra h
    have hh := hg (subset_tsupport _ h)
    exact (not_lt_of_ge ((min_le_left _ _).trans (hsep m hmn))) hh

private theorem derivative_bound (g : V→ℝ) (hg : HasCompactSupport g)
    (hs : ContDiff ℝ ∞ g) (k : ℕ) :
    ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ k g x‖≤M := by
  have h : BddAbove (range fun x=>‖iteratedFDeriv ℝ k g x‖) := by
    apply (hs.continuous_iteratedFDeriv (mod_cast le_top)).norm.bddAbove_range_of_hasCompactSupport
    exact (hg.iteratedFDeriv (𝕜:=ℝ) (n:=k)).comp_left norm_zero
  obtain ⟨M,hM⟩ := h
  exact ⟨M,fun x=>hM (mem_range_self x)⟩

private def decay (n : ℕ) : ℝ := ((1/2:ℝ)^n)/8

private theorem decay_pos (n : ℕ) : 0<decay n := by
  unfold decay
  positivity

private theorem decay_sum : HasSum decay (1/4:ℝ) := by
  have h := (hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).div_const 8
  norm_num [decay] at h ⊢
  exact h

private theorem finite_order_envelopes (g : ℕ→V→ℝ)
    (hg : ∀ n, HasCompactSupport (g n)) (hs : ∀ n, ContDiff ℝ ∞ (g n)) :
    ∃ b : ℕ → ℝ, (∀ n,0<b n) ∧
      ∀ n k, k≤n+2 → ∀ x, b n*‖iteratedFDeriv ℝ k (g n) x‖ ≤ decay n := by
  choose M hM using fun n k => derivative_bound (g n) (hg n) (hs n) k
  let A (n : ℕ) : Finset ℝ := ((Finset.range (n+3)).image (M n))
  have hA (n : ℕ) : (A n).Nonempty := by
    refine ⟨M n 0, Finset.mem_image_of_mem _ ?_⟩
    simp
  let B (n : ℕ) : ℝ := max ((A n).max' (hA n)) 1
  have hB (n : ℕ) : 0<B n := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨fun n=>decay n/B n,fun n=>div_pos (decay_pos n) (hB n),?_⟩
  intro n k hk x
  have hle : ‖iteratedFDeriv ℝ k (g n) x‖ ≤ B n :=
    (hM n k x).trans <| (Finset.le_max' _ _ (Finset.mem_image_of_mem (M n)
      (Finset.mem_range.mpr (by omega)))).trans (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_left hle (div_nonneg (decay_pos n).le (hB n).le)).trans_eq
    (div_mul_cancel₀ _ (hB n).ne')

private def monotonize (b : ℕ → ℝ) : ℕ→ℝ
  | 0 => b 0
  | n+1 => min (monotonize b n / 2) (b (n+1))

private theorem monotonize_pos {b : ℕ→ℝ} (hb : ∀ n,0<b n) (n : ℕ) :
    0<monotonize b n := by
  induction n with
  | zero => exact hb 0
  | succ n ih => exact lt_min (by linarith) (hb _)

private theorem monotonize_le (b : ℕ→ℝ) (n : ℕ) :
    monotonize b n≤b n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact min_le_right _ _

private theorem monotonize_strictAnti {b : ℕ→ℝ} (hb : ∀ n,0<b n) :
    StrictAnti (monotonize b) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact (min_le_left _ _).trans_lt (by linarith [monotonize_pos hb n])

/-- Smooth interpolant with small second derivative. The decreasing
costs are chosen uniformly enough to control all derivative orders,
including at accumulation points of the support balls. -/
theorem smooth_interpolant (p : ℕ→V) (hunit : ∀ n, ‖p n‖=1)
    (hiso : isolatedVisits p) :
    ∃ a : ℕ→ℝ, StrictAnti a ∧ (∀ n,0<a n) ∧ ∃ f : V→ℝ,
      ContDiff ℝ ∞ f ∧ f 0=0 ∧ (∀ n, f (p n)=a n) ∧
      (∀ x,0≤f x) ∧ ∀ x, ‖iteratedFDeriv ℝ 2 f x‖≤(1/4:ℝ) := by
  choose g hg hs hnon hzero hon hother using fun n=>one_bump p hunit hiso n
  obtain ⟨b,hb,hbound⟩ := finite_order_envelopes g hg hs
  let a := monotonize b
  let term (n : ℕ) : V → ℝ := a n • g n
  have hapos : ∀ n,0<a n := monotonize_pos hb
  have ht (n : ℕ) : ContDiff ℝ ∞ (term n) := (hs n).const_smul (a n)
  have hder (n k : ℕ) (hk : k≤n+2) (x : V) :
      ‖iteratedFDeriv ℝ k (term n) x‖≤decay n := by
    change ‖iteratedFDeriv ℝ k (a n • g n) x‖≤decay n
    rw [iteratedFDeriv_const_smul_apply ((hs n).contDiffAt.of_le (mod_cast le_top)),
      norm_smul,Real.norm_of_nonneg (hapos n).le]
    exact (mul_le_mul_of_nonneg_right (monotonize_le b n) (norm_nonneg _)).trans (hbound n k hk x)
  have hsum (x : V) : Summable (fun n => term n x) := by
    apply Summable.of_norm_bounded decay_sum.summable
    intro n
    simpa only [norm_iteratedFDeriv_zero] using hder n 0 (Nat.zero_le _) x
  let f (x : V) := ∑' n, term n x
  have hf : ContDiff ℝ ∞ f := by
    refine contDiff_tsum_of_eventually ht (fun _ _=>decay_sum.summable) ?_
    intro k _
    rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
    exact ⟨k,fun n hn x => hder n k (by omega) x⟩
  have he₂ (x : V) :
      iteratedFDeriv ℝ 2 f x = ∑' n,iteratedFDeriv ℝ 2 (term n) x := by
    apply iteratedFDeriv_tsum_apply (N:=(2:ℕ∞)) (v:=fun _ n => decay n)
    · exact fun n=>(ht n).of_le (mod_cast le_top)
    · exact fun _ _=>decay_sum.summable
    · intro k n y hk
      have hk' : k≤2 := by exact_mod_cast hk
      exact hder n k (by omega) y
    · exact le_rfl
  refine ⟨a,monotonize_strictAnti hb,hapos,f,hf,?_,?_,?_,?_⟩
  · simp [f,term,hzero]
  · intro n
    unfold f
    rw [tsum_eq_single n]
    · simp [term,hon]
    · intro m hmn
      simp [term,hother m n hmn.symm]
  · intro x
    exact tsum_nonneg (fun n=>mul_nonneg (hapos n).le (hnon n x))
  · intro x
    rw [he₂]
    have hbnd (n : ℕ) := hder n 2 (by omega) x
    have hsum' : Summable (fun n => ‖iteratedFDeriv ℝ 2 (term n) x‖) :=
      Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hbnd decay_sum.summable
    calc
      _ ≤ ∑' n,‖iteratedFDeriv ℝ 2 (term n) x‖ := norm_tsum_le_tsum_norm hsum'
      _ ≤ ∑' n,decay n := hsum'.tsum_le_tsum hbnd decay_sum.summable
      _ = _ := decay_sum.tsum_eq

#print axioms smooth_interpolant

end
end GaoHan
