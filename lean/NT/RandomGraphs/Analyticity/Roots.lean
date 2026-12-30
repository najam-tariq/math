import NT.RandomGraphs.Analyticity.Hazard
import Mathlib.Analysis.Calculus.ImplicitContDiff

namespace BJR
open Set Filter
open scoped Topology ContDiff
noncomputable section

def domain : Set (ℝ × ℝ) := Ioo (3/4) (5/4) ×ˢ Ioo (9/10) 1

theorem domain_open : IsOpen domain := isOpen_Ioo.prod isOpen_Ioo

theorem domain_convex : Convex ℝ domain := (convex_Ioo _ _).prod (convex_Ioo _ _)

def leafGap (b : ℝ) (v : (ℝ × ℝ) × ℝ) : ℝ :=
  hazard v.2 - v.1.1*v.2 - v.1.1*b*v.1.2

theorem leafGap_smooth (b : ℝ) (p : ℝ × ℝ) {r : ℝ} (hr : r<1) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (leafGap b) (p,r) := by
  have hg : ContDiffAt ℝ n hazard r := hazard_smooth hr
  have hh : ContDiffAt ℝ n (fun v : (ℝ × ℝ) × ℝ => hazard v.2) (p,r) :=
    hg.comp (g := hazard) (f := (Prod.snd : (ℝ × ℝ) × ℝ → ℝ)) (p,r) contDiffAt_snd
  unfold leafGap
  fun_prop

theorem leaf_exists {b : ℝ} (hb : 0<b) (hb' : b≤1/256) {p : ℝ × ℝ}
    (hp : p∈domain) : ∃ r∈Ioo (0:ℝ) (1/2), leafGap b (p,r)=0 := by
  rcases hp with ⟨⟨hc,hc'⟩,⟨hu,hu'⟩⟩
  have hc0 : 0<p.1 := by linarith
  have hu0 : 0<p.2 := by linarith
  have hQ := mul_pos (mul_pos hc0 hb) hu0
  have hg0 : leafGap b (p,0)<0 := by simp [leafGap,hazard_zero,hQ]
  have hg₁ : 0<leafGap b (p,1/2) := by
    have h := hazard_lower_three (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
    have hQ' : p.1*b*p.2 ≤ (5/4:ℝ)*(1/256)*1 :=
      mul_le_mul (mul_le_mul hc'.le hb' hb.le (by norm_num)) hu'.le hu0.le (by norm_num)
    unfold leafGap
    norm_num at h hQ'
    change 0 < hazard (1/2) - p.1*(1/2)-p.1*b*p.2
    linarith only [h,hc',hQ']
  have hC : ContinuousOn (fun r : ℝ => leafGap b (p,r)) (Icc 0 (1/2)) := by
    intro r hr
    have hR : r<1 := hr.2.trans_lt (by norm_num)
    exact ((leafGap_smooth b p hR (n := 1)).continuousAt.comp
      (continuousAt_const.prodMk (continuousAt_id' r))).continuousWithinAt
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num) hC ⟨hg0.le,hg₁.le⟩
  refine ⟨r,⟨lt_of_le_of_ne hr.1 ?_,lt_of_le_of_ne hr.2 ?_⟩,he⟩
  · intro h
    subst r
    exact hg0.ne he
  · intro h
    subst r
    exact hg₁.ne he.symm

noncomputable def leafRoot (b : ℝ) (p : ℝ × ℝ) : ℝ := by
  classical
  exact if h : ∃ r∈Ioo (0:ℝ) (1/2), leafGap b (p,r)=0 then Classical.choose h else 0

theorem leaf_spec {b : ℝ} (hb : 0<b) (hb' : b≤1/256) {p : ℝ × ℝ} (hp : p∈domain) :
    leafRoot b p ∈ Ioo (0:ℝ) (1/2) ∧ leafGap b (p,leafRoot b p)=0 := by
  unfold leafRoot
  rw [dif_pos (leaf_exists hb hb' hp)]
  exact Classical.choose_spec (leaf_exists hb hb' hp)

theorem leaf_root_eq {b r : ℝ} (hb : 0<b) (hb' : b≤1/256) {p : ℝ × ℝ}
    (hp : p∈domain) (hr : r∈Ioo (0:ℝ) 1) (he : leafGap b (p,r)=0) : r=leafRoot b p := by
  have hQ : 0 < p.1*b*p.2 := mul_pos (mul_pos (by have := hp.1.1; linarith) hb)
    (by have := hp.2.1; linarith)
  obtain ⟨h,he'⟩ := leaf_spec hb hb' hp
  refine unique_positive_root (c := p.1) hQ hr.1 hr.2 h.1 (h.2.trans (by norm_num)) ?_ ?_
  · exact sub_eq_zero.mp he
  · exact sub_eq_zero.mp he'

def slope (b : ℝ) (p : ℝ × ℝ) : ℝ := hazard₁ (leafRoot b p)-p.1

theorem leaf_slope {b : ℝ} (hb : 0<b) (hb' : b≤1/256) {p : ℝ × ℝ}
    (hp : p∈domain) : 0<slope b p ∧ leafRoot b p/2≤slope b p ∧ p.1*b*p.2≤(slope b p)^2 := by
  obtain ⟨hr,he⟩ := leaf_spec hb hb' hp
  have hQ : 0 < p.1*b*p.2 := mul_pos (mul_pos (by have := hp.1.1; linarith) hb)
    (by have := hp.2.1; linarith)
  exact root_slope hr.1 (hr.2.trans (by norm_num)) hQ (sub_eq_zero.mp he)

theorem leaf_slope_sqrt {b : ℝ} (hb : 0<b) (hb' : b≤1/256) {p : ℝ × ℝ} (hp : p∈domain) :
    Real.sqrt b / 2 ≤ slope b p := by
  obtain ⟨hd,_,hq⟩ := leaf_slope hb hb' hp
  have h₁ := (mul_le_mul_of_nonneg_right (show (3/4:ℝ)≤p.1 from hp.1.1.le) hb.le)
  have h₂ := mul_le_mul h₁ (show (9/10:ℝ)≤p.2 from hp.2.1.le) (by norm_num)
    (mul_nonneg (show 0≤p.1 from (by have := hp.1.1; linarith)) hb.le)
  have hbQ : b/4 ≤ p.1*b*p.2 := by linarith only [h₂,hb]
  have hrs : (Real.sqrt b/2)^2≤(slope b p)^2 := by nlinarith only [Real.sq_sqrt hb.le,hbQ,hq]
  exact (sq_le_sq₀ (by positivity) hd.le).mp hrs

#print axioms leaf_exists
#print axioms leaf_slope_sqrt
end
end BJR
