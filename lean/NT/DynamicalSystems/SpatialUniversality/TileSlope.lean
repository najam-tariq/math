import NT.DynamicalSystems.SpatialUniversality.CubicBridge
import NT.DynamicalSystems.SpatialUniversality.TileSeries

namespace FeigenbaumSpatial
open Set Filter Function
open scoped Topology
noncomputable section

/-- A provisional derivative, linearly filled in between the two
outer seam values. Only the parabola and cubic are kept verbatim. -/
def initialSlope (a x : ℝ) :=
  if x≤a then -2*x/a else if x≤1-a then bridgeSlope a x
  else -1/(2*a)-(x-(1-a))/(2*a^2)

def backward (a x : ℝ) := min 1 (Real.sqrt ((1-x)/a))
def targetSlope (a y : ℝ) := initialSlope a (max a y)/(2*max a y)
def weight (a x : ℝ) := 1/(2*max (1-a) (backward a x))
def defect (a x : ℝ) :=
  if x≤1-a then 0 else targetSlope a (backward a x)-initialSlope a (min 1 x)

structure TileSlope (a : ℝ) (D : ℝ→ℝ) : Prop where
  cont : Continuous D
  tip : ∀ x≤a, D x= -2*x/a
  gap : ∀ x∈Icc a (1-a), D x=bridgeSlope a x
  endSlope : D 1= -1/a
  chain : ∀ x∈Ioc (0:ℝ) 1, D (transition a x)=D x/(2*x)

variable {a : ℝ} (ha : ScaleRange a)
include ha

theorem initialSlope_spec :
    Continuous (initialSlope a) ∧ initialSlope a 1= -1/a ∧
    ∀ x∈Icc a (1-a), initialSlope a x=bridgeSlope a x := by
  have hp := ha.pos
  have hlt : a<1-a := by linarith only [ha.2]
  have ha1 : a<1 := by linarith only [ha.2]
  obtain ⟨_,_,hl,hr⟩ := bridge_ends ha
  refine ⟨?_,?_,?_⟩
  · have h1 : Continuous (fun x : ℝ => -2*x/a) := by fun_prop
    have h2 : Continuous (bridgeSlope a) := by unfold bridgeSlope fraction; fun_prop
    have h3 : Continuous (fun x : ℝ => -1/(2*a)-(x-(1-a))/(2*a^2)) := by fun_prop
    apply h1.if_le (h2.if_le h3 continuous_id continuous_const (by
      intro x hx
      change x=1-a at hx
      simp [hx,hr])) continuous_id continuous_const
    intro x hx
    change x=a at hx
    simp only [id_eq,hx,if_pos hlt.le,hl]
    field_simp
  · rw [initialSlope,if_neg ha1.not_ge,if_neg (by linarith : ¬(1:ℝ)≤1-a)]
    field_simp
    ring
  · intro x hx
    rcases hx.1.eq_or_lt with h|h
    · rw [←h,initialSlope,if_pos le_rfl,hl]
      field_simp
    · rw [initialSlope,if_neg h.not_ge,if_pos hx.2]

theorem backward_low (x : ℝ) (hx : x≤1-a) : backward a x=1 := by
  apply min_eq_left
  rw [Real.one_le_sqrt,le_div_iff₀ ha.pos]
  linarith only [hx]

theorem backward_transition {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    backward a (transition a x)=x := by
  have hp := ha.pos
  unfold backward transition
  rw [sub_sub_cancel,mul_div_cancel_left₀ _ hp.ne',Real.sqrt_sq hx.1,min_eq_right hx.2]

theorem defect_spec :
    Continuous (defect a) ∧ ∀ x≥(1:ℝ), defect a x=0 := by
  have hp := ha.pos
  have ha1 : a<1 := by linarith only [ha.2]
  obtain ⟨hB,h1,_⟩ := initialSlope_spec ha
  have hr : Continuous (backward a) := by unfold backward; fun_prop
  have hT : Continuous (targetSlope a) :=
    (hB.comp (continuous_const.max continuous_id)).div
      (continuous_const.mul (continuous_const.max continuous_id))
      (fun x => (mul_pos (by norm_num) (hp.trans_le (le_max_left a x))).ne')
  constructor
  · apply continuous_const.if_le ((hT.comp hr).sub (hB.comp (continuous_const.min continuous_id)))
      continuous_id continuous_const
    intro x hx
    change x=1-a at hx
    simp only [comp_apply,id_eq,hx,backward_low ha _ le_rfl,targetSlope,
      max_eq_right ha1.le,h1,min_eq_right (by linarith : 1-a≤1)]
    rw [(initialSlope_spec ha).2.2 _ ⟨by linarith only [ha.2],le_rfl⟩,(bridge_ends ha).2.2.2]
    ring
  · intro x hx
    have hrx : backward a x=0 := by
      rw [backward,Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hx) hp.le),min_eq_right zero_le_one]
    rw [defect,if_neg (by linarith : ¬x≤1-a),hrx,min_eq_left hx,h1,targetSlope,
      max_eq_left hp.le,initialSlope,if_pos le_rfl]
    field_simp
    ring

theorem exists_tile_slope : ∃ D, TileSlope a D := by
  have hp := ha.pos
  have hlt : a<1-a := by linarith only [ha.2]
  obtain ⟨hB,h1,hgap⟩ := initialSlope_spec ha
  obtain ⟨he,hz⟩ := defect_spec ha
  have hb : Continuous (backward a) := by unfold backward; fun_prop
  have hpos (x : ℝ) : 0<2*max (1-a) (backward a x) :=
    mul_pos (by norm_num) ((hp.trans hlt).trans_le (le_max_left _ _))
  have hw : Continuous (weight a) :=
    continuous_const.div (continuous_const.mul (continuous_const.max hb)) (fun x => (hpos x).ne')
  have hbound (x : ℝ) : |weight a x|≤2/3 := by
    rw [weight,abs_of_pos (one_div_pos.mpr (hpos x)),div_le_iff₀ (hpos x)]
    linarith only [le_max_left (1-a) (backward a x),ha.2]
  have hs (x : ℝ) (hx : x∉Icc (0:ℝ) 1) : defect a x=0 := by
    rcases lt_or_ge x 0 with h|h
    · exact if_pos (show x≤1-a by linarith)
    · exact hz x (le_of_not_ge (fun hh => hx ⟨h,hh⟩))
  let S := Iic (1-a) ∪ ({1} : Set ℝ)
  have hS : MapsTo (backward a) S S := by
    rintro x (hx|hx)
    · rw [backward_low ha x hx]
      exact Or.inr rfl
    · rw [show x=1 from hx]
      exact Or.inl (show backward a 1≤1-a by simpa [backward] using (hp.trans hlt).le)
  have h0 (x : ℝ) (hx : x∈S) : defect a x=0 := by
    rcases hx with hx|hx
    · exact if_pos (show x≤1-a from hx)
    · exact hz x (show x=1 from hx).ge
  obtain ⟨u,hu,huE,hu0⟩ := continuous_correction he hw hb hbound hs S hS h0
  have hlo (x : ℝ) (hx : x≤1-a) : u x=0 := hu0 x (Or.inl hx)
  refine ⟨initialSlope a+u,hB.add hu,?_,?_,?_,?_⟩
  · intro x hx
    rw [Pi.add_apply,hlo x (hx.trans hlt.le),add_zero,initialSlope,if_pos hx]
  · intro x hx
    rw [Pi.add_apply,hlo x hx.2,add_zero,hgap x hx]
  · rw [Pi.add_apply,hu0 1 (Or.inr rfl),add_zero,h1]
  · intro x hx
    obtain ⟨hx0,hx1⟩ := hx
    rcases hx1.eq_or_lt with rfl|hx1
    · have ht : transition a 1=1-a := by simp [transition]
      rw [ht,Pi.add_apply,Pi.add_apply,hlo _ le_rfl,hu0 1 (Or.inr rfl),add_zero,add_zero,
        hgap _ ⟨hlt.le,le_rfl⟩,(bridge_ends ha).2.2.2,h1]
      ring
    have hm : 1-a<transition a x := by
      have h2 : x^2<1 := by nlinarith
      unfold transition
      linarith only [mul_lt_mul_of_pos_left h2 hp]
    have ht : transition a x≤1 := sub_le_self _ (by positivity)
    rw [Pi.add_apply,Pi.add_apply,huE (transition a x),defect,if_neg hm.not_ge,
      min_eq_right ht,weight,backward_transition ha ⟨hx0.le,hx1.le⟩]
    rcases le_total x (1-a) with h|h
    · rw [hlo x h,mul_zero,add_zero,add_zero,targetSlope]
      rcases le_total a x with hh|hh
      · rw [max_eq_right hh]; ring
      · simp only [max_eq_left hh,initialSlope,if_pos le_rfl,if_pos hh]
        field_simp
        ring
    · rw [targetSlope,max_eq_right (hlt.le.trans h),max_eq_right h]
      ring

#print axioms exists_tile_slope
#print axioms initialSlope_spec
#print axioms defect_spec

end
end FeigenbaumSpatial
