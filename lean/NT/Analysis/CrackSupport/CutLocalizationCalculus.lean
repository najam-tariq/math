import NT.Analysis.CrackSupport.CutGainBounds
import Mathlib.Analysis.Calculus.DerivativeTest

open Set Real Filter
open scoped Topology

namespace MumfordShah
noncomputable section

/-- A version of the second derivative necessary condition that accepts
an explicitly computed derivative on a neighborhood of the point. -/
theorem second_derivative_nonpos_at_local_max {f g : ℝ → ℝ} {x v : ℝ}
    (hM : IsLocalMax f x) (h₁ : ∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t)
    (h₂ : HasDerivAt g v x) : v≤0 := by
  have hEq : deriv f =ᶠ[𝓝 x] g := h₁.mono fun _ ht => ht.deriv
  have hD : HasDerivAt (deriv f) v x := h₂.congr_of_eventuallyEq hEq
  by_contra! hv
  have hm := isLocalMin_of_deriv_deriv_pos (hD.deriv.symm ▸ hv) hM.deriv_eq_zero
    h₁.self_of_nhds.continuousAt
  have hConst : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hM,hm] with t hmax hmin
    exact le_antisymm hmax hmin
  have hConst' : deriv f =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    simpa only [deriv_const'] using hConst.deriv
  have hz : deriv (deriv f) x=0 := by simpa only [deriv_const] using hConst'.deriv_eq
  rw [hD.deriv] at hz
  linarith only [hz,hv]

theorem hasDerivAt_cothR {x : ℝ} (hx : 0<x) : HasDerivAt cothR (1-(cothR x)^2) x := by
  have hS : sinh x≠0 := (sinh_pos_iff.mpr hx).ne'
  have h := (hasDerivAt_cosh x).div (hasDerivAt_sinh x) hS
  change HasDerivAt cothR ((sinh x*sinh x-cosh x*cosh x)/(sinh x)^2) x at h
  have he : (sinh x*sinh x-cosh x*cosh x)/(sinh x)^2=1-(cothR x)^2 := by
    unfold cothR
    field_simp [hS]
  exact he ▸ h

/-- The factor multiplying squared slope at a physical split between
two neighboring cuts. -/
def splitWeight (μ a b t : ℝ) : ℝ := cothR (μ*(t-a))+cothR (μ*(b-t))

def splitImbalance (μ a b t : ℝ) : ℝ := cothR (μ*(b-t))-cothR (μ*(t-a))

theorem splitWeight_gt_two {μ a b t : ℝ} (hμ : 0<μ) (ht : t ∈ Ioo a b) :
    2<splitWeight μ a b t := by
  unfold splitWeight
  linarith only [one_lt_cothR (mul_pos hμ (sub_pos.mpr ht.1)),
    one_lt_cothR (mul_pos hμ (sub_pos.mpr ht.2))]

theorem splitWeight_derivative {μ a b t : ℝ} (hμ : 0<μ) (ht : t ∈ Ioo a b) :
    HasDerivAt (splitWeight μ a b) (μ*splitImbalance μ a b t*splitWeight μ a b t) t := by
  have hL := (hasDerivAt_cothR (mul_pos hμ (sub_pos.mpr ht.1))).comp t
    (((hasDerivAt_id t).sub_const a).const_mul μ)
  have hR := (hasDerivAt_cothR (mul_pos hμ (sub_pos.mpr ht.2))).comp t
    (((hasDerivAt_id t).const_sub b).const_mul μ)
  convert hL.add hR using 1
  dsimp only [splitWeight,splitImbalance]
  ring

theorem splitImbalance_derivative {μ a b t : ℝ} (hμ : 0<μ) (ht : t ∈ Ioo a b) :
    HasDerivAt (splitImbalance μ a b)
      (μ*((cothR (μ*(b-t)))^2+(cothR (μ*(t-a)))^2-2)) t := by
  have hL := (hasDerivAt_cothR (mul_pos hμ (sub_pos.mpr ht.1))).comp t
    (((hasDerivAt_id t).sub_const a).const_mul μ)
  have hR := (hasDerivAt_cothR (mul_pos hμ (sub_pos.mpr ht.2))).comp t
    (((hasDerivAt_id t).const_sub b).const_mul μ)
  convert hR.sub hL using 1
  ring

/-- The analytical step in the two-neighbor localization proof. At a
local maximum of the actual squared-slope gain, a saving of at least the
cut price forces the datum derivative strictly above one. -/
theorem slope_gt_one_at_split_gain_max {μ a b x : ℝ} (hμ : 0<μ) (hx : x ∈ Ioo a b)
    {G Gd : ℝ → ℝ} {u : Piece} (hu : Fitted μ G u a b)
    (hG : HasDerivAt G (Gd x) x) (hv₀ : 0≤u.d x)
    (hmax : IsLocalMax (fun t => (u.d t)^2*splitWeight μ a b t) x)
    (hprice : 2 ≤ (u.d x)^2*splitWeight μ a b x) :
    1 < Gd x := by
  let v := u.d
  let d (t : ℝ) := μ^2*(u.f t-G t)
  let w := splitImbalance μ a b
  let S := splitWeight μ a b
  let A (t : ℝ) := 2*v t*d t+μ*w t*(v t)^2
  let F (t : ℝ) := (v t)^2*S t
  let B := (cothR (μ*(b-x)))^2+(cothR (μ*(x-a)))^2-2
  have hS₂ : 2<S x := splitWeight_gt_two hμ hx
  have hS : 0<S x := by linarith only [hS₂]
  have hv : 0<v x := by
    by_contra! hh
    have hz : v x=0 := le_antisymm hh hv₀
    change 2≤(v x)^2*S x at hprice
    norm_num [hz] at hprice
  have hF (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt F (A t*S t) t := by
    have hh : HasDerivAt v (d t) t := hu t (uIcc_of_le (hx.1.trans hx.2).le ▸ Ioo_subset_Icc_self ht)
    have h := (hh.pow 2).mul (splitWeight_derivative hμ ht)
    convert h using 1
    simp only [A, w,S, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    ring
  have hzero : A x=0 := (mul_eq_zero.mp (hmax.hasDerivAt_eq_zero (hF x hx))).resolve_right hS.ne'
  have hD : d x=-(μ*w x*v x)/2 := by
    have h := mul_eq_zero.mp (show v x*(2*d x+μ*w x*v x)=0 by
      convert hzero using 1
      dsimp [A]; ring)
    linarith only [h.resolve_left hv.ne']
  have hV : HasDerivAt v (d x) x := hu x (uIcc_of_le (hx.1.trans hx.2).le ▸ Ioo_subset_Icc_self hx)
  have hd : HasDerivAt d (μ^2*(v x-Gd x)) x := ((u.derivative x).sub hG).const_mul _
  have hW : HasDerivAt w (μ*B) x := splitImbalance_derivative hμ hx
  have hA : HasDerivAt A ((μ^2*v x)*(v x*(S x)^2/2-2*Gd x)) x := by
    have h := ((hV.mul hd).const_mul 2).add ((hW.const_mul μ).mul (hV.pow 2))
    convert h using 1
    · funext t
      change 2*v t*d t+μ*w t*(v t)^2=2*(v t*d t)+(μ*w t)*(v t)^2
      ring
    · simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
      change _ = 2*(d x*d x+v x*(μ^2*(v x-Gd x))) +
        ((μ*(μ*B))*(v x)^2+(μ*w x)*(2*v x*d x))
      rw [hD]
      dsimp only [B,S,w,splitWeight,splitImbalance]
      ring
  have hDer : HasDerivAt (fun t => A t*S t) (((μ^2*v x)*(v x*(S x)^2/2-2*Gd x))*S x) x := by
    simpa only [hzero,zero_mul,add_zero] using hA.mul (splitWeight_derivative hμ hx)
  have hn : ∀ᶠ t in 𝓝 x, t ∈ Ioo a b := isOpen_Ioo.mem_nhds hx
  have hNon := second_derivative_nonpos_at_local_max (f := F) hmax (hn.mono hF) hDer
  have hf : v x*(S x)^2/2-2*Gd x≤0 := by
    by_contra! hh
    exact (not_lt_of_ge hNon) (mul_pos (mul_pos (mul_pos (sq_pos_of_pos hμ) hv) hh) hS)
  have hLower : v x*(S x)^2/4≤Gd x := by linarith only [hf]
  have hStrict : 1<v x*(S x)^2/4 := by
    by_contra! h
    have hh : (v x*(S x)^2/4)^2≤1^2 :=
      pow_le_pow_left₀ (by positivity) h 2
    have hS₃ : (2:ℝ)^3<(S x)^3 := pow_lt_pow_left₀ hS₂ (by norm_num) (by norm_num)
    have hPrice : 2≤(v x)^2*S x := hprice
    have hp := mul_le_mul_of_nonneg_right hPrice (pow_nonneg hS.le 3)
    nlinarith only [hh,hS₃,hp]
  exact hStrict.trans_le hLower

/-- The one-cut analogue, when the deleted fit is periodic and the
hyperbolic weight is constant. -/
theorem slope_gt_one_at_periodic_gain_max {μ x S : ℝ} (hμ : 0<μ) (hS : 0<S) (hS' : S<2)
    {G Gd : ℝ → ℝ} {u : Piece}
    (hU : ∀ᶠ t in 𝓝 x, HasDerivAt u.d (μ^2*(u.f t-G t)) t)
    (hG : HasDerivAt G (Gd x) x) (hv₀ : 0≤u.d x)
    (hMax : IsLocalMax (fun t => (u.d t)^2) x) (hprice : 2≤(u.d x)^2*S) :
    1 < Gd x := by
  have hv : 1<u.d x := by
    by_contra! h
    have hh := pow_le_pow_left₀ hv₀ h 2
    have hmul := mul_le_mul_of_nonneg_right hh hS.le
    linarith only [hmul,hprice,hS']
  have hmax : IsLocalMax u.d x := by
    have hc : ContinuousAt u.d x := hU.self_of_nhds.continuousAt
    have hn := hc.tendsto.eventually (Ioi_mem_nhds (zero_lt_one.trans hv))
    filter_upwards [hMax,hn] with t ht hh
    exact nonneg_le_nonneg_of_sq_le_sq (le_of_lt (zero_lt_one.trans hv)) (by simpa only [pow_two] using ht)
  have hd := ((u.derivative x).sub hG).const_mul (μ^2)
  have h := second_derivative_nonpos_at_local_max hmax hU hd
  have h' : u.d x-Gd x≤0 := by
    by_contra! hh
    exact (not_lt_of_ge h) (mul_pos (sq_pos_of_pos hμ) hh)
  exact hv.trans_le (sub_nonpos.mp h')

#print axioms slope_gt_one_at_split_gain_max
#print axioms slope_gt_one_at_periodic_gain_max

end
end MumfordShah
