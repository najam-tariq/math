import NT.RandomGraphs.Analyticity.Kernel
import NT.RandomGraphs.Analyticity.Hazard

namespace BJR
open Filter
open scoped Topology
noncomputable section

def cube (f : Vector) : Prop := ∀ s, f s ∈ Set.Icc (0:ℝ) 1

def offspring (f : Vector) : Vector
  | none => 8*f none+∑' i,feedback i*f (some i)
  | some i => f (some i)+bridge i*f none

def step (c : ℝ) (f : Vector) (s : TypeIndex) : ℝ :=
  1-Real.exp (-c*offspring f s)

theorem cube_summable {f : Vector} (hf : cube f) :
    Summable (fun i => feedback i*f (some i)) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (feedback_pos i).le (hf _).1)
    (fun i => mul_le_of_le_one_right (feedback_pos i).le (hf _).2) feedback_summable

theorem offspring_nonneg {f : Vector} (hf : cube f) (s : TypeIndex) :
    0 ≤ offspring f s := by
  cases s
  · exact add_nonneg (mul_nonneg (by norm_num) (hf none).1)
      (tsum_nonneg fun i => mul_nonneg (feedback_pos i).le (hf _).1)
  · exact add_nonneg (hf _).1 (mul_nonneg (bridge_pos _).le (hf none).1)

theorem step_cube {c : ℝ} (hc : 0≤c) {f : Vector} (hf : cube f) :
    cube (step c f) := by
  intro s
  refine ⟨sub_nonneg.mpr ((Real.exp_le_one_iff).mpr ?_), sub_le_self _ (Real.exp_pos _).le⟩
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (offspring_nonneg hf s)

theorem step_mono {c : ℝ} (hc : 0≤c) {f g : Vector} (hf : cube f) (hg : cube g)
    (hfg : ∀ s, f s≤g s) : ∀ s, step c f s≤step c g s := by
  intro s
  apply sub_le_sub_left (Real.exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc)
  cases s
  · exact add_le_add (mul_le_mul_of_nonneg_left (hfg none) (by norm_num))
      ((cube_summable hf).tsum_le_tsum (fun i =>
        mul_le_mul_of_nonneg_left (hfg _) (feedback_pos i).le) (cube_summable hg))
  · exact add_le_add (hfg _) (mul_le_mul_of_nonneg_left (hfg none) (bridge_pos _).le)

def approx (c : ℝ) : ℕ → Vector
  | 0 => fun _ => 1
  | n+1 => step c (approx c n)

def survival (c : ℝ) (s : TypeIndex) : ℝ := ⨅ n : ℕ, approx c n s

theorem approx_cube {c : ℝ} (hc : 0≤c) (n : ℕ) : cube (approx c n) := by
  induction n with
  | zero => intro s; norm_num [approx]
  | succ n hn => exact step_cube hc hn

theorem approx_antitone {c : ℝ} (hc : 0≤c) (s : TypeIndex) :
    Antitone (fun n => approx c n s) := by
  apply antitone_nat_of_succ_le
  have aux (n : ℕ) (t : TypeIndex) : approx c (n+1) t ≤ approx c n t := by
    induction n generalizing t with
    | zero => exact (approx_cube hc 1 t).2
    | succ n hn => exact step_mono hc (approx_cube hc (n+1)) (approx_cube hc n) hn t
  exact fun n => aux n s

theorem approx_bddBelow {c : ℝ} (hc : 0≤c) (s : TypeIndex) :
    BddBelow (Set.range fun n => approx c n s) :=
  ⟨0, by rintro x ⟨n,rfl⟩; exact (approx_cube hc n s).1⟩

theorem survival_cube {c : ℝ} (hc : 0≤c) : cube (survival c) := by
  intro s
  exact ⟨le_ciInf fun n => (approx_cube hc n s).1, ciInf_le (approx_bddBelow hc s) 0⟩

theorem approx_tendsto {c : ℝ} (hc : 0≤c) (s : TypeIndex) :
    Tendsto (fun n => approx c n s) atTop (𝓝 (survival c s)) :=
  tendsto_atTop_ciInf (approx_antitone hc s) (approx_bddBelow hc s)

theorem offspring_tendsto {c : ℝ} (hc : 0≤c) (s : TypeIndex) :
    Tendsto (fun n => offspring (approx c n) s) atTop (𝓝 (offspring (survival c) s)) := by
  cases s with
  | none =>
    refine (tendsto_const_nhds.mul (approx_tendsto hc none)).add ?_
    refine tendsto_tsum_of_dominated_convergence feedback_summable
      (fun i => tendsto_const_nhds.mul (approx_tendsto hc (some i))) ?_
    exact Eventually.of_forall fun n i => by
      rw [Real.norm_of_nonneg (mul_nonneg (feedback_pos i).le (approx_cube hc n _).1)]
      exact mul_le_of_le_one_right (feedback_pos i).le (approx_cube hc n _).2
  | some i =>
    exact (approx_tendsto hc (some i)).add (tendsto_const_nhds.mul (approx_tendsto hc none))

theorem survival_fixed {c : ℝ} (hc : 0≤c) (s : TypeIndex) :
    survival c s = step c (survival c) s := by
  refine tendsto_nhds_unique ((approx_tendsto hc s).comp (tendsto_add_atTop_nat 1)) ?_
  change Tendsto (fun n => 1-Real.exp (-c*offspring (approx c n) s)) atTop
    (𝓝 (1-Real.exp (-c*offspring (survival c) s)))
  exact tendsto_const_nhds.sub
    ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul (offspring_tendsto hc s)))

/-- The limit from the all-ones vector dominates every subsolution in the cube. -/
theorem subsolution_le_survival {c : ℝ} (hc : 0≤c) {f : Vector}
    (hf : cube f) (hsub : ∀ s, f s≤step c f s) (s : TypeIndex) :
    f s ≤ survival c s := by
  apply le_ciInf
  intro n
  induction n generalizing s with
  | zero => exact (hf s).2
  | succ n hn => exact (hsub s).trans (step_mono hc hf (approx_cube hc n) hn s)

def hubTest : Vector
  | none => 19/20
  | some _ => 0

theorem hubTest_cube : cube hubTest := by intro s; cases s <;> norm_num [hubTest]

theorem hubTest_hub_strict {c : ℝ} (hc : 3/4≤c) : hubTest none < step c hubTest none := by
  have h2 : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h5 : (32:ℝ)≤Real.exp 5 := by
    calc
      (32:ℝ) = 2^5 := by norm_num
      _ ≤ (Real.exp 1)^5 := pow_le_pow_left₀ (by norm_num) h2 5
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
  have ho : offspring hubTest none = 8 * (19/20) := by simp [offspring,hubTest]
  have hc5 : (5:ℝ)≤c*offspring hubTest none := by rw [ho]; linarith
  have hp : 20 < Real.exp (c*offspring hubTest none) :=
    lt_of_lt_of_le (by norm_num) (h5.trans (Real.exp_le_exp.mpr hc5))
  have hm : Real.exp (-c*offspring hubTest none) < 1/20 := by
    rw [neg_mul,Real.exp_neg]
    have h := inv_lt_inv₀ (Real.exp_pos (c*offspring hubTest none)) (by norm_num : (0:ℝ)<20)
    simpa [one_div] using h.mpr hp
  dsimp [hubTest,step]
  linarith

theorem survival_hub_high {c : ℝ} (hc : 3/4≤c) : 19/20 < survival c none := by
  have hc0 : 0≤c := by linarith
  have hsub (s : TypeIndex) : hubTest s≤step c hubTest s := by
    cases s
    · exact (hubTest_hub_strict hc).le
    · exact (step_cube hc0 hubTest_cube _).1
  exact (hubTest_hub_strict hc).trans_le ((step_mono hc0 hubTest_cube (survival_cube hc0)
    (subsolution_le_survival hc0 hubTest_cube hsub) none).trans_eq (survival_fixed hc0 none).symm)

theorem survival_lt_one {c : ℝ} (hc : 0≤c) (s : TypeIndex) : survival c s<1 := by
  rw [survival_fixed hc s]
  exact sub_lt_self _ (Real.exp_pos _)

theorem survival_leaf_pos {c : ℝ} (hc : 3/4≤c) (i : ℕ) : 0<survival c (some i) := by
  have hc0 : 0<c := by linarith
  have hp : 0 < offspring (survival c) (some i) := by
    exact add_pos_of_nonneg_of_pos (survival_cube hc0.le _).1
      (mul_pos (bridge_pos i) (by linarith [survival_hub_high hc]))
  rw [survival_fixed hc0.le (some i),step]
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc0) hp))

theorem hazard_survival {c : ℝ} (hc : 0≤c) (s : TypeIndex) :
    hazard (survival c s)=c*offspring (survival c) s := by
  have h : 1-survival c s=Real.exp (-c*offspring (survival c) s) := by
    have he := survival_fixed hc s
    change survival c s = 1-Real.exp (-c*offspring (survival c) s) at he
    linarith only [he]
  rw [hazard,h,Real.log_exp]
  ring

def rho (c : ℝ) : ℝ := ∑' s, mass s * survival c s

theorem rho_eq {c : ℝ} (hc : 0≤c) :
    rho c = (1/2)*survival c none+∑' i,leafMass i*survival c (some i) := by
  unfold rho
  rw [tsum_option]
  · rfl
  · exact Summable.of_nonneg_of_le
      (fun s => mul_nonneg (mass_pos s).le (survival_cube hc s).1)
      (fun s => mul_le_of_le_one_right (mass_pos s).le (survival_cube hc s).2) mass_summable

#print axioms survival_fixed
#print axioms survival_hub_high
end
end BJR
