import NT.RandomGraphs.Analyticity.Hub
import NT.RandomGraphs.Analyticity.CenteredSeries

namespace BJR
open Set Filter
open scoped Topology ContDiff
noncomputable section

def leaves (i : ℕ) (c : ℝ) : ℝ := leafRoot (bridge i) (params c)

theorem leaves_smooth (i : ℕ) {c : ℝ} (hc : c∈Ioo (3/4:ℝ) (5/4)) :
    ContDiffAt ℝ 2 (leaves i) c := by
  have hP : ContDiffAt ℝ 2 params c := contDiffAt_id.prodMk (hub_smooth hc)
  exact (leafRoot_smooth (bridge_pos i) (bridge_small i) (params_domain hc) (by norm_num)).comp
    (f := params) (g := leafRoot (bridge i)) c hP

theorem params_hasDerivAt {c : ℝ} (hc : c∈Ioo (3/4:ℝ) (5/4)) :
    HasDerivAt params (1,deriv hub c) c :=
  (hasDerivAt_id c).prodMk ((hub_smooth hc).differentiableAt (by norm_num)).hasDerivAt

theorem leaves_hasDerivAt (i : ℕ) {c : ℝ} (hc : c∈Ioo (3/4:ℝ) (5/4)) :
    HasDerivAt (leaves i)
      (rc (bridge i) (params c)+ru (bridge i) (params c)*deriv hub c) c := by
  simpa [leaves] using
    (leaf_hasFDerivAt (bridge_pos i) (bridge_small i) (params_domain hc)).comp_hasDerivAt c
      (params_hasDerivAt hc)

theorem second_leaves (i : ℕ) {c : ℝ} (hc : c∈Ioo (3/4:ℝ) (5/4)) :
    second (leaves i) c = rcc (bridge i) (params c)+
      2*rcu (bridge i) (params c)*deriv hub c+
      ruu (bridge i) (params c)*(deriv hub c)^2+
      ru (bridge i) (params c)*second hub c := by
  let b := bridge i
  let V (t : ℝ) := rc b (params t)+ru b (params t)*deriv hub t
  have hEv : deriv (leaves i) =ᶠ[𝓝 c] V := by
    filter_upwards [Ioo_mem_nhds hc.1 hc.2] with t ht
    exact (leaves_hasDerivAt i ht).deriv
  have h₂ : ContDiffOn ℝ 2 hub (Ioo (3/4:ℝ) (5/4)) :=
    fun t ht => (hub_smooth ht).contDiffWithinAt
  have h₁ : ContDiffOn ℝ 1 (deriv hub) (Ioo (3/4:ℝ) (5/4)) :=
    h₂.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h' := ((h₁ c hc).contDiffAt (Ioo_mem_nhds hc.1 hc.2)).differentiableAt_one.hasDerivAt
  have hRc : HasDerivAt (fun t => rc b (params t))
      (rcc b (params c)+rcu b (params c)*deriv hub c) c := by
    simpa using (rc_hasFDerivAt (bridge_pos i) (bridge_small i) (params_domain hc)).comp_hasDerivAt c
      (params_hasDerivAt hc)
  have hRu : HasDerivAt (fun t => ru b (params t))
      (rcu b (params c)+ruu b (params c)*deriv hub c) c := by
    simpa using (ru_hasFDerivAt (bridge_pos i) (bridge_small i) (params_domain hc)).comp_hasDerivAt c
      (params_hasDerivAt hc)
  have h := hRc.add (hRu.mul h')
  have hh := hEv.hasDerivAt_iff.mpr h
  unfold second
  rw [hh.deriv]
  change _ = _
  dsimp [b]
  ring

def errorTerm (b : ℝ) (p : ℝ × ℝ) (x y : ℝ) : ℝ :=
  2*rcu b p*x + ruu b p*x^2 + ru b p*y

theorem errorTerm_bound {b : ℝ} (hb : 0<b) (hb' : b≤1/256)
    {p : ℝ × ℝ} (hp : p∈domain) {x y K : ℝ} (hK : 0≤K) (hx : |x|≤K) (hy : |y|≤K) :
    |errorTerm b p x y|≤307*K+72*K^2 := by
  obtain ⟨_,hC,hU⟩ := leaf_second_bounds hb hb' hp
  obtain ⟨_,_,hP0,hP⟩ := leaf_first_bounds hb hb' hp
  have hs : Real.sqrt b≤1 := (Real.sqrt_le_iff).2 ⟨zero_le_one,by linarith⟩
  have hP' : |ru b p|≤3 := by rw [abs_of_nonneg hP0]; linarith
  have hU' : |ruu b p|≤72 := by linarith
  have hxc : |x^2|≤K^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hA : |2*rcu b p*x|≤304*K := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have hr := mul_le_mul (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ)≤2)) hx
      (abs_nonneg x) (by norm_num)
    linarith only [hr]
  have hB : |ruu b p*x^2|≤72*K^2 := by
    rw [abs_mul]
    exact mul_le_mul hU' hxc (abs_nonneg _) (by norm_num)
  have hD : |ru b p*y|≤3*K := by
    rw [abs_mul]
    exact mul_le_mul hP' hy (abs_nonneg _) (by norm_num)
  have hT := (abs_add_le (2*rcu b p*x+ruu b p*x^2) (ru b p*y)).trans
    (add_le_add (abs_add_le _ _) (le_refl _))
  exact hT.trans (by linarith only [hA,hB,hD])

theorem leaves_second_control {c : ℝ} (hc : c∈Ioo (3/4:ℝ) (5/4))
    {K : ℝ} (hK : 0≤K) (h₁ : |deriv hub c|≤K) (h₂ : |second hub c|≤K) (i : ℕ) :
    rcc (bridge i) (params c)-(307*K+72*K^2) ≤ second (leaves i) c := by
  have h := abs_le.mp (errorTerm_bound (bridge_pos i) (bridge_small i) (params_domain hc) hK h₁ h₂)
  unfold errorTerm at h
  rw [second_leaves i hc]
  linarith only [h.1]

theorem aggregate_summable {c : ℝ} (hc : c∈Ioo (3/4:ℝ) (5/4)) :
    Summable (fun i => leafMass i*leaves i c) := by
  have h (i : ℕ) := (leaf_spec (bridge_pos i) (bridge_small i) (params_domain hc)).1
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (leafMass_pos i).le (h i).1.le)
    (fun i => mul_le_of_le_one_right (leafMass_pos i).le ((h i).2.le.trans (by norm_num))) leaf_summable

end
end BJR
