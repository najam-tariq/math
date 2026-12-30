import NT.DynamicalSystems.SpatialUniversality.LinearExtension

namespace FeigenbaumSpatial
open Set Filter Function
open scoped Topology
noncomputable section

def coord (a x : ℝ) := (x+1+a)/(2+2*a)
def old (a y : ℝ) := (2+2*a)*y-1-a
def level (a : ℝ) := (2+a)/(2+2*a)
def shape (a : ℝ) (F : ℝ→ℝ) (y : ℝ) := (F (old a y)+1+a)/(2+a)
def mult (a : ℝ) (F : ℝ→ℝ) (y : ℝ) := level a * shape a F y

variable {a : ℝ} {F : ℝ→ℝ}

theorem level_bounds (ha : ScaleRange a) : 9/10 ≤ level a ∧ level a < 1 := by
  have hp := ha.pos
  rw [level,le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [hp,ha.2]

theorem coord_zero (ha : 0<a) : coord a 0=1/2 := by unfold coord; field_simp; ring

theorem old_coord (ha : 0<a) (x : ℝ) : old a (coord a x)=x := by
  unfold old coord
  rw [mul_div_cancel₀ _ (by positivity)]
  ring

theorem coord_old (ha : 0<a) (y : ℝ) : coord a (old a y)=y := by
  unfold old coord
  field_simp
  ring

theorem coord_increases (ha : 0<a) : StrictMono (coord a) :=
  fun _ _ h => div_lt_div_of_pos_right (add_lt_add_left (add_lt_add_left h 1) a) (by positivity)

theorem old_increases (ha : 0<a) : StrictMono (old a) :=
  fun _ _ h => sub_lt_sub_right (sub_lt_sub_right (mul_lt_mul_of_pos_left h (by positivity)) 1) a

theorem mult_coord (ha : 0<a) (F : ℝ→ℝ) (x : ℝ) :
    mult a F (coord a x)=coord a (F x) := by
  rw [mult,shape,old_coord ha,level,coord]
  field_simp

theorem shape_deriv (h : LinearModel a F) (y : ℝ) :
    HasDerivAt (shape a F) (deriv F (old a y)*(2+2*a)/(2+a)) y := by
  have hO : HasDerivAt (old a) (2+2*a) y := by
    simpa only [id_eq,mul_one] using ((((hasDerivAt_id y).const_mul (2+2*a)).sub_const 1).sub_const a)
  have hF := (h.smooth.differentiable one_ne_zero (old a y)).hasDerivAt.comp y hO
  exact ((hF.add_const 1).add_const a).div_const _

theorem mult_deriv (h : LinearModel a F) (x : ℝ) :
    HasDerivAt (mult a F) (deriv F x) (coord a x) := by
  have hp := h.a_pos
  have hh := (shape_deriv h (coord a x)).const_mul (level a)
  rw [old_coord hp,show level a*(deriv F x*(2+2*a)/(2+a))=deriv F x by
    unfold level; field_simp] at hh
  exact hh

structure Hump (f : ℝ→ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  endpoints : f 0=0 ∧ f 1=0
  peak : f (1/2)=1
  rising : StrictMonoOn f (Icc 0 (1/2))
  falling : StrictAntiOn f (Icc (1/2) 1)
  positive : ∀ y∈Ioo (0:ℝ) 1, 0<f y
  unique_peak : ∀ y∈Icc (0:ℝ) 1, y≠1/2 → f y<1
  quadratic : ∃ C>0, ∀ᶠ y in 𝓝 (1/2:ℝ), f y=1-C*(y-1/2)^2

theorem shape_tip (h : LinearModel a F) {y : ℝ} (hy : old a y∈Icc (-a) a) :
    shape a F y=1-((2+2*a)^2/(a*(2+a)))*(y-1/2)^2 := by
  have hp := h.a_pos
  rw [shape,h.tip _ hy,old]
  field_simp
  ring

theorem shape_hump (h : LinearModel a F) : Hump (shape a F) := by
  have hp := h.a_pos
  have hO : ContDiff ℝ 1 (old a) := by unfold old; fun_prop
  have he : old a (1/2)=0 := by unfold old; ring
  have h0 : shape a F 0=0 := by
    rw [shape,h.left _ (by unfold old; linarith),old]
    ring
  have h1 : shape a F 1=0 := by
    rw [shape,h.right _ (by unfold old; linarith),old]
    field_simp
    ring
  have hm : shape a F (1/2)=1 := by
    rw [shape,he,h.identities.1]
    field_simp
    ring
  have hr : StrictMonoOn (shape a F) (Icc 0 (1/2)) := by
    intro x hx y hy hxy
    have hi (z : ℝ) (hz : z≤1/2) : old a z∈Iic 0 := ((old_increases hp).monotone hz).trans_eq he
    have hh := h.rising (hi x hx.2) (hi y hy.2) (old_increases hp hxy)
    exact div_lt_div_of_pos_right (by linarith only [hh] : F (old a x)+1+a<F (old a y)+1+a)
      (by positivity : 0<2+a)
  have hf : StrictAntiOn (shape a F) (Icc (1/2) 1) := by
    intro x hx y hy hxy
    have hi (z : ℝ) (hz : 1/2≤z) : old a z∈Ici 0 := he.symm.le.trans ((old_increases hp).monotone hz)
    have hh := h.falling (hi x hx.1) (hi y hy.1) (old_increases hp hxy)
    exact div_lt_div_of_pos_right (by linarith only [hh] : F (old a y)+1+a<F (old a x)+1+a)
      (by positivity : 0<2+a)
  refine ⟨?_,⟨h0,h1⟩,hm,hr,hf,?_,?_,?_⟩
  · exact (((h.smooth.comp hO).add contDiff_const).add contDiff_const).div_const _
  · intro y hy
    rcases le_total y (1/2) with hl|hl
    · exact h0.symm.trans_lt (hr (by norm_num) ⟨hy.1.le,hl⟩ hy.1)
    · exact h1.symm.trans_lt (hf ⟨hl,hy.2.le⟩ (by norm_num) hy.2)
  · intro y hy hne
    rcases hne.lt_or_gt with hl|hl
    · exact (hr ⟨hy.1,hl.le⟩ (by norm_num) hl).trans_eq hm
    · exact (hf (by norm_num) ⟨hl.le,hy.2⟩ hl).trans_eq hm
  · refine ⟨(2+2*a)^2/(a*(2+a)),by positivity,?_⟩
    have hi : Icc (-a) a∈𝓝 (old a (1/2)) := he.symm ▸ Icc_mem_nhds (neg_lt_zero.mpr hp) hp
    exact (hO.continuous.continuousAt.tendsto.eventually_mem hi).mono fun _ hh => shape_tip h hh

#print axioms shape_hump
#print axioms mult_coord
#print axioms mult_deriv

end
end FeigenbaumSpatial
