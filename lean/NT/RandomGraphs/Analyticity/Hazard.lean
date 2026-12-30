import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace BJR
open Filter Set
open scoped Topology ContDiff

noncomputable section

def hazard (s : ℝ) : ℝ := -Real.log (1-s)
def hazard₁ (s : ℝ) : ℝ := (1-s)⁻¹
def hazard₂ (s : ℝ) : ℝ := ((1-s)⁻¹)^2

theorem hazard_zero : hazard 0=0 := by norm_num [hazard]

theorem hazard_deriv {s : ℝ} (hs : s<1) : HasDerivAt hazard (hazard₁ s) s := by
  have h1 : HasDerivAt (fun t : ℝ=>1-t) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  have h2 := ((Real.hasDerivAt_log (sub_pos.mpr hs).ne').comp s h1).neg
  simpa [hazard,hazard₁,Function.comp_def] using h2

theorem hazard₁_deriv {s : ℝ} (hs : s<1) : HasDerivAt hazard₁ (hazard₂ s) s := by
  have h1 : HasDerivAt (fun t : ℝ=>1-t) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  simpa [hazard₁,hazard₂,inv_pow] using h1.inv (sub_pos.mpr hs).ne'

theorem hazard_smooth {s : ℝ} (hs : s<1) {n : WithTop ℕ∞} : ContDiffAt ℝ n hazard s := by
  have h : ContDiffAt ℝ n (fun t : ℝ=>1-t) s := by fun_prop
  exact (h.log (sub_pos.mpr hs).ne').neg

theorem hazard₁_smooth {s : ℝ} (hs : s<1) {n : WithTop ℕ∞} : ContDiffAt ℝ n hazard₁ s := by
  unfold hazard₁
  have h : ContDiffAt ℝ n (fun t : ℝ=>1-t) s := by fun_prop
  exact h.inv (sub_pos.mpr hs).ne'

theorem compare_from_zero {F F' : ℝ→ℝ} {r : ℝ} (hr : 0≤r)
    (h : ∀ x∈Icc 0 r, HasDerivAt F (F' x) x)
    (h' : ∀ x∈Icc 0 r, 0≤F' x) : F 0≤F r := by
  have hcont : ContinuousOn F (Icc 0 r) := fun x hx=>(h x hx).continuousAt.continuousWithinAt
  have hm : MonotoneOn F (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hcont
    · exact fun x hx=>(h x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(h x (interior_subset hx)).deriv]
      exact h' x (interior_subset hx)
  exact hm ⟨le_rfl,hr⟩ ⟨hr,le_rfl⟩ hr

theorem hazard_lower_three {r : ℝ} (h₀ : 0≤r) (h₁ : r<1) :
    r+r^2/2+r^3/3≤hazard r := by
  let F (x : ℝ) := hazard x - (x+x^2/2+x^3/3)
  let D (x : ℝ) := hazard₁ x - (1+x+x^2)
  have hd (x : ℝ) (hx : x∈Icc 0 r) : HasDerivAt F (D x) x := by
    have hf := hazard_deriv (hx.2.trans_lt h₁)
    have hg := (((hasDerivAt_id x).add (((hasDerivAt_id x).pow 2).div_const 2)).add
      (((hasDerivAt_id x).pow 3).div_const 3))
    have he : HasDerivAt (fun x : ℝ=>x+x^2/2+x^3/3) (1+x+x^2) x := by
      convert hg using 1 <;> norm_num <;> ring
    exact hf.sub he
  have hD (x : ℝ) (hx : x∈Icc 0 r) : 0≤D x := by
    have hp : 0 < 1-x := sub_pos.mpr (hx.2.trans_lt h₁)
    have he : D x = x^3/(1-x) := by
      unfold D hazard₁
      field_simp [hp.ne']
      ring
    rw [he]
    exact div_nonneg (pow_nonneg hx.1 _) hp.le
  have hh := compare_from_zero h₀ hd hD
  have h0 : F 0=0 := by dsimp [F]; norm_num [hazard_zero]
  rw [h0] at hh
  exact sub_nonneg.mp hh

theorem hazard_ge {r : ℝ} (h₀ : 0≤r) (h₁ : r<1) : r≤hazard r := by
  have hd := hazard_lower_three h₀ h₁
  linarith [sq_nonneg r, pow_nonneg h₀ 3]

theorem hazard_gap_ge {r : ℝ} (h₀ : 0≤r) (h₁ : r<1) :
    r^2/2≤hazard r-r := by
  linarith [hazard_lower_three h₀ h₁, pow_nonneg h₀ 3]

theorem hazard_tangent {r : ℝ} (h₀ : 0≤r) (h₁ : r<1) :
    hazard r + r^2/2≤ r*hazard₁ r := by
  let F (x : ℝ) := x*hazard₁ x - hazard x - x^2/2
  let D (x : ℝ) := x*(hazard₂ x-1)
  have hd (x : ℝ) (hx : x∈Icc 0 r) : HasDerivAt F (D x) x := by
    have hlt := hx.2.trans_lt h₁
    have hh := (((hasDerivAt_id x).mul (hazard₁_deriv hlt)).sub
      (hazard_deriv hlt)).sub (((hasDerivAt_id x).pow 2).div_const 2)
    convert hh using 1 <;> norm_num [D] <;> ring
  have hD (x : ℝ) (hx : x∈Icc 0 r) : 0≤D x := by
    apply mul_nonneg hx.1
    apply sub_nonneg.mpr
    unfold hazard₂
    have hp : 0<1-x := sub_pos.mpr (hx.2.trans_lt h₁)
    have hle : 1-x ≤ 1 := by linarith [hx.1]
    exact one_le_pow₀ ((one_le_inv₀ hp).mpr hle)
  have hh := compare_from_zero h₀ hd hD
  have h0 : F 0=0 := by dsimp [F]; simp [hazard_zero]
  rw [h0] at hh
  change 0≤r*hazard₁ r-hazard r-r^2/2 at hh
  linarith only [hh]

theorem hazard_le_tangent {r : ℝ} (h₀ : 0≤r) (h₁ : r<1) :
    hazard r≤r*hazard₁ r := by
  linarith [hazard_tangent h₀ h₁,sq_nonneg r]

theorem root_slope {c q r : ℝ} (hr : 0<r) (hr' : r<1)
    (hq : 0<q) (h : hazard r-c*r=q) :
    0<hazard₁ r-c ∧ r/2≤hazard₁ r-c ∧ q≤(hazard₁ r-c)^2 := by
  have ht := hazard_tangent hr.le hr'
  let D := hazard₁ r-c
  have hA : q+r^2/2≤r*D := by unfold D; nlinarith only [h,ht]
  have hD : r/2≤D := by
    by_contra! hn
    have hc := mul_lt_mul_of_pos_left hn hr
    nlinarith only [hc,hA,hq]
  exact ⟨(by linarith only [hr,hD]),hD,by nlinarith only [hA,sq_nonneg (D-r)]⟩

theorem unique_positive_root {c q x y : ℝ} (hq : 0<q)
    (hx : 0<x) (hx' : x<1) (hy : 0<y) (hy' : y<1)
    (hX : hazard x-c*x=q) (hY : hazard y-c*y=q) : x=y := by
  have aux {r s : ℝ} (hr : 0<r) (hS : s<1) (hrs : r<s)
      (hrq : hazard r-c*r=q) (hsq : hazard s-c*s=q) : False := by
    have hr1 := hrs.trans hS
    have hD := (root_slope hr hr1 hq hrq).1
    let F (u : ℝ) := hazard u-c*u
    have hd (u : ℝ) (hu : u∈Icc r s) :
        HasDerivAt F (hazard₁ u-c) u := by
      have he := (hazard_deriv (hu.2.trans_lt hS)).sub ((hasDerivAt_id u).const_mul c)
      simpa [F] using he
    have hp (u : ℝ) (hu : u∈Icc r s) : 0<hazard₁ u-c := by
      have ha : hazard₁ r ≤ hazard₁ u := by
        unfold hazard₁
        exact inv_anti₀ (sub_pos.mpr (hu.2.trans_lt hS)) (sub_le_sub_left hu.1 1)
      linarith only [hD,ha]
    have hmono : StrictMonoOn F (Icc r s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc r s)
        (fun u hu=>(hd u hu).continuousAt.continuousWithinAt)
      intro u hu
      rw [(hd u (interior_subset hu)).deriv]
      exact hp u (interior_subset hu)
    have hh := hmono ⟨le_rfl,hrs.le⟩ ⟨hrs.le,le_rfl⟩ hrs
    exact lt_irrefl q (by simpa [F,hrq,hsq] using hh)
  rcases lt_trichotomy x y with h|h|h
  · exact (aux hx hy' h hX hY).elim
  · exact h
  · exact (aux hy hx' h hY hX).elim

#print axioms root_slope
#print axioms unique_positive_root
end
end BJR
