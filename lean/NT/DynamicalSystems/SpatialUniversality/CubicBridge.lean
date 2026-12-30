import NT.DynamicalSystems.SpatialUniversality.Stationarity

namespace FeigenbaumSpatial
open Set Filter Function
open scoped Topology
noncomputable section

def ScaleRange (a : ℝ) : Prop := (249:ℝ)/1000≤a ∧ a≤1/4

theorem ScaleRange.pos {a : ℝ} (h : ScaleRange a) : 0<a :=
  (by norm_num : (0:ℝ)<249/1000).trans_le h.1

def bend (a : ℝ) := 6*(1+1/(4*a)-(1-a-a^2)/(1-2*a))
def fraction (a x : ℝ) := (x-a)/(1-2*a)
def bridgeSlope (a x : ℝ) :=
  let t := fraction a x;
  -2*(1-t)-t/(2*a)+bend a*t*(1-t)

def bridge (a x : ℝ) :=
  let t := fraction a x;
  1-a+(1-2*a)*(-2*t+t^2-t^2/(4*a)+bend a*(t^2/2-t^3/3))

variable {a : ℝ} (ha : ScaleRange a)
include ha

theorem bridge_ends :
    bridge a a=1-a ∧ bridge a (1-a)=a^2 ∧
    bridgeSlope a a= -2 ∧ bridgeSlope a (1-a)= -1/(2*a) := by
  have hp := ha.pos
  have hd : 0<1-2*a := by linarith only [ha.2]
  have hr : fraction a (1-a)=1 := by
    unfold fraction
    rw [show 1-a-a=1-2*a by ring,div_self hd.ne']
  unfold bridge bridgeSlope
  simp only [hr,show fraction a a=0 by simp [fraction]]
  unfold bend
  refine ⟨by ring,?_,by ring,by ring⟩
  have hh := div_mul_cancel₀ (1-a-a^2) hd.ne'
  linear_combination -hh

theorem bridge_deriv (x : ℝ) : HasDerivAt (bridge a) (bridgeSlope a x) x := by
  have hd : 0<1-2*a := by linarith only [ha.2]
  have hp := ha.pos
  have ht : HasDerivAt (fraction a) (1/(1-2*a)) x :=
    ((hasDerivAt_id x).sub_const a).div_const _
  have h2 := ht.pow 2
  have h3 := ht.pow 3
  have he := (((((ht.const_mul (-2)).add h2).sub (h2.div_const (4*a))).add
    (((h2.div_const 2).sub (h3.div_const 3)).const_mul (bend a))).const_mul (1-2*a)).const_add (1-a)
  convert he using 1
  unfold bridgeSlope
  dsimp only
  field_simp
  ring

theorem bridge_decrease (x : ℝ) (hx : x∈Icc a (1-a)) : bridgeSlope a x≤ -41/40 := by
  have hp := ha.pos
  have hd : 0<1-2*a := by linarith only [ha.2]
  have h1 : 1/(4*a)≤250/249 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [ha.1]
  have h2 : 1375/1004≤(1-a-a^2)/(1-2*a) := by
    rw [le_div_iff₀ hd]
    have he : a^2≤1/16 := by nlinarith only [mul_le_mul_of_nonneg_left ha.2 hp.le,ha.2]
    linarith only [he,ha.1,ha.2]
  have hC : bend a≤39/10 := by unfold bend; linarith only [h1,h2]
  let t := fraction a x;
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have hu : t≤1 := by
    unfold t fraction
    rw [div_le_iff₀ hd]
    linarith only [hx.2]
  have hs : 2*t≤t/(2*a) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ha.2 ht]
  have hmul := mul_le_mul_of_nonneg_right hC (mul_nonneg ht (sub_nonneg.mpr hu))
  change -2*(1-t)-t/(2*a)+bend a*t*(1-t)≤ -41/40
  nlinarith only [hs,hmul,sq_nonneg (t-1/2)]

#print axioms bridge_ends
#print axioms bridge_deriv
#print axioms bridge_decrease

end
end FeigenbaumSpatial
