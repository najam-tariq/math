import NT.DynamicalSystems.InformationDimension.RadialExtension

open Set Real MeasureTheory

namespace FOY
noncomputable section
namespace Strips

variable (B : Strips)

abbrev phasePeriod : Set ℝ := Ico (0:ℝ) 1

def halfOpenTrap : Set (ℝ × ℝ) := Ico (0:ℝ) 1 ×ˢ phasePeriod

def band (b : Bool) : Set ℝ := Ico (B.offset b) (B.offset b+B.scale b)

theorem halfOpenTrap_subset : halfOpenTrap ⊆ trap :=
  fun _ h => ⟨⟨h.1.1,h.1.2.le⟩,h.2⟩

theorem chartStep_halfOpen_mem {z : ℝ × ℝ} (hz : z ∈ halfOpenTrap) :
    B.chartStep z ∈ halfOpenTrap := by
  let i := B.param.phaseBranch z.2
  have hs : 0 < B.scale i := B.scale_pos i
  change (B.offset i+B.scale i*z.1, B.param.phaseAdvance z.2) ∈ halfOpenTrap
  refine ⟨⟨add_nonneg (B.lower i) (mul_nonneg hs.le hz.1.1),?_⟩,
    B.param.phaseAdvance_mem hz.2⟩
  have hu : B.offset i+B.scale i ≤ 1 := B.upper i
  exact (add_lt_add_of_le_of_lt le_rfl
    ((mul_lt_mul_of_pos_left hz.1.2 hs).trans_eq (mul_one _))).trans_le hu

theorem chartStep_bijOn_inside :
    BijOn B.chartStep halfOpenTrap ((B.band false ∪ B.band true) ×ˢ phasePeriod) := by
  refine ⟨?_, B.chartStep_injOn.mono halfOpenTrap_subset,?_⟩
  · intro z hz
    let i := B.param.phaseBranch z.2
    have hb : (B.chartStep z).1 ∈ B.band i := by
      change B.offset i ≤ B.offset i+B.scale i*z.1 ∧
        B.offset i+B.scale i*z.1 < B.offset i+B.scale i
      exact ⟨le_add_of_nonneg_right (mul_nonneg (B.scale_pos i).le hz.1.1),
        add_lt_add_of_le_of_lt le_rfl
          ((mul_lt_mul_of_pos_left hz.1.2 (B.scale_pos i)).trans_eq (mul_one _))⟩
    refine ⟨?_,B.param.phaseAdvance_mem hz.2⟩
    change (B.chartStep z).1 ∈ B.band (B.param.phaseBranch z.2) at hb
    cases h : B.param.phaseBranch z.2
    · exact Or.inl (by rwa [h] at hb)
    · exact Or.inr (by rwa [h] at hb)
  · intro z hz
    have he : ∃ i : Bool, z.1 ∈ B.band i := by
      rcases hz.1 with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    obtain ⟨i,hi⟩ := he
    let r := (z.1-B.offset i)/B.scale i
    let y := B.param.phaseInsert i z.2
    have hL : B.offset i ≤ z.1 := hi.1
    have hU : z.1 < B.offset i+B.scale i := hi.2
    have hr : r ∈ Ico (0:ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.mpr hL) (B.scale_pos i).le,
        (div_lt_iff₀ (B.scale_pos i)).mpr ?_⟩
      linarith only [hU]
    refine ⟨(r,y),⟨hr,B.param.phaseInsert_mem i hz.2⟩,?_⟩
    refine Prod.ext ?_ (B.param.phaseAdvance_insert i hz.2)
    change B.offset (B.param.phaseBranch y)+B.scale (B.param.phaseBranch y)*r = z.1
    rw [show B.param.phaseBranch y = i from B.param.phaseBranch_insert i hz.2]
    dsimp [r]
    field_simp [(B.scale_pos i).ne']
    <;> ring

/-- A choice of which strip lies first in the radial ordering, with room
on both sides of the two images inside the trapping interval. -/
structure InteriorPlacement where
  left : Bool
  lower : 0 < B.offset left
  between : B.offset left+B.scale left < B.offset (!left)
  upper : B.offset (!left)+B.scale (!left) < 1

namespace InteriorPlacement

variable {B}

def a (H : B.InteriorPlacement) : ℝ := B.offset H.left
def b (H : B.InteriorPlacement) : ℝ := B.offset H.left+B.scale H.left
def c (H : B.InteriorPlacement) : ℝ := B.offset (!H.left)
def d (H : B.InteriorPlacement) : ℝ := B.offset (!H.left)+B.scale (!H.left)

theorem ab (H : B.InteriorPlacement) : H.a<H.b :=
  lt_add_of_pos_right _ (B.scale_pos H.left)

theorem cd (H : B.InteriorPlacement) : H.c<H.d :=
  lt_add_of_pos_right _ (B.scale_pos (!H.left))

theorem band_union (H : B.InteriorPlacement) :
    B.band false ∪ B.band true = Ico H.a H.b ∪ Ico H.c H.d := by
  cases h : H.left <;> simp [band,a,b,c,d,h,union_comm]

/-- Explicit extension on the polar chart. Outside the trapping interval
the phase is unchanged and one of three affine radial branches is used. -/
def extendedChart (H : B.InteriorPlacement) (z : ℝ × ℝ) : ℝ × ℝ :=
  if z.1 ∈ Ico (0:ℝ) 1 then B.chartStep z
  else (outsideRadial H.a H.b H.c H.d z.1,z.2)

theorem extendedChart_on_trap (H : B.InteriorPlacement) {z : ℝ × ℝ}
    (hz : z ∈ halfOpenTrap) : H.extendedChart z = B.chartStep z :=
  if_pos hz.1

theorem extendedChart_bijOn (H : B.InteriorPlacement) :
    BijOn H.extendedChart polarDomain polarDomain := by
  have hA : -1<H.a := (by norm_num : (-1:ℝ)<0).trans H.lower
  have hB : H.b<H.c := H.between
  let U := Ico H.a H.b ∪ Ico H.c H.d
  let V := outerOutput H.a H.b H.c H.d
  have hIn : BijOn H.extendedChart halfOpenTrap (U ×ˢ phasePeriod) := by
    have h := B.chartStep_bijOn_inside
    rw [H.band_union] at h
    exact h.congr (fun _ hx => (H.extendedChart_on_trap hx).symm)
  have hOut : BijOn H.extendedChart (outerInput ×ˢ phasePeriod) (V ×ˢ phasePeriod) := by
    have h := (outsideRadial_bijOn hA H.ab.le hB H.cd.le).prodMap
      (Set.bijOn_id phasePeriod)
    apply h.congr
    intro z hz
    change Prod.map (outsideRadial H.a H.b H.c H.d) id z = H.extendedChart z
    have hn : z.1 ∉ Ico (0:ℝ) 1 := by
      intro he
      rcases hz.1 with ((hl|hm)|hr)
      · have hh : z.1 < -1/2 := hl.2
        linarith only [he.1,hh]
      · exact (not_lt_of_ge he.1) hm.2
      · exact (not_lt_of_ge hr) he.2
    rw [extendedChart,if_neg hn]
    rfl
  have hd : Disjoint (U ×ˢ phasePeriod) (V ×ˢ phasePeriod) :=
    Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp
      (radial_output_disjoint H.ab hB H.cd) hx.1 hy.1)
  have he₁ : halfOpenTrap ∪ (outerInput ×ˢ phasePeriod) = polarDomain := by
    rw [halfOpenTrap,← Set.union_prod,radial_input_cover]
    rfl
  have he₂ : (U ×ˢ phasePeriod) ∪ (V ×ˢ phasePeriod) = polarDomain := by
    rw [← Set.union_prod]
    change (Ico H.a H.b ∪ Ico H.c H.d ∪ outerOutput H.a H.b H.c H.d) ×ˢ phasePeriod = _
    rw [radial_output_cover hA H.ab hB H.cd]
    rfl
  have h := bijOn_union_disjoint_targets hIn hOut hd
  rwa [he₁,he₂] at h

def planarBaker (H : B.InteriorPlacement) (z : ℂ) : ℂ :=
  if z=0 then 0 else
    let y := H.extendedChart (polarRead z)
    annularPoint y.1 y.2

theorem planarBaker_on_trap (H : B.InteriorPlacement) {z : ℝ × ℝ} (hz : z∈halfOpenTrap) :
    H.planarBaker (annularPoint z.1 z.2) = annularPoint (B.chartStep z).1 (B.chartStep z).2 := by
  have hp : z ∈ polarDomain := ⟨(by norm_num : (-1:ℝ)<0).trans_le hz.1.1,hz.2⟩
  rw [planarBaker,if_neg (polarPoint_ne_zero hp),polarRead_left hp,H.extendedChart_on_trap hz]

theorem planarBaker_bijective (H : B.InteriorPlacement) : Function.Bijective H.planarBaker := by
  have hn {z : ℂ} (hz : z≠0) : H.planarBaker z ≠ 0 := by
    rw [planarBaker,if_neg hz]
    exact polarPoint_ne_zero (H.extendedChart_bijOn.mapsTo (polarRead_mem hz))
  constructor
  · intro x y he
    by_cases hx : x=0
    · subst x
      exact (show y=0 from by
        by_contra hy
        exact hn hy (he.symm.trans (if_pos rfl))).symm
    by_cases hy : y=0
    · subst y
      exact (hn hx (he.trans (if_pos rfl))).elim
    have hl : H.extendedChart (polarRead x) = H.extendedChart (polarRead y) :=
      polar_injOn (H.extendedChart_bijOn.mapsTo (polarRead_mem hx))
        (H.extendedChart_bijOn.mapsTo (polarRead_mem hy))
        (by simpa [planarBaker,hx,hy] using he)
    have hr := H.extendedChart_bijOn.injOn (polarRead_mem hx) (polarRead_mem hy) hl
    rw [← polarRead_right x,← polarRead_right y,hr]
  · intro z
    by_cases hz : z=0
    · exact ⟨0,by simpa [planarBaker] using hz.symm⟩
    obtain ⟨u,hu,he⟩ := H.extendedChart_bijOn.surjOn (polarRead_mem hz)
    refine ⟨annularPoint u.1 u.2,?_⟩
    rw [planarBaker,if_neg (polarPoint_ne_zero hu),polarRead_left hu,he,polarRead_right]

#print axioms InteriorPlacement.planarBaker_bijective

end InteriorPlacement
end Strips
end
end FOY
