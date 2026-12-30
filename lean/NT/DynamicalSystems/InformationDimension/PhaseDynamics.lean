import NT.DynamicalSystems.InformationDimension.CylinderInformation

open Set Real MeasureTheory

namespace FOY
noncomputable section
namespace Params

variable (P : Params)

def cut : ℝ := 1-P.p

theorem cut_pos : 0<P.cut := sub_pos.mpr P.p_lt_one

theorem cut_lt_one : P.cut < 1 := by
  unfold cut
  linarith only [P.p_pos]

def phaseWidth (b : Bool) : ℝ := cond b P.p P.cut

theorem phaseWidth_pos (b : Bool) : 0<P.phaseWidth b := by
  cases b
  · exact P.cut_pos
  · exact P.p_pos

def phaseInsert (b : Bool) (y : ℝ) : ℝ :=
  cond b P.cut 0 + P.phaseWidth b*y

def phaseBranch (y : ℝ) : Bool := if y < P.cut then false else true

def phaseAdvance (y : ℝ) : ℝ :=
  if y < P.cut then y/P.cut else (y-P.cut)/P.p

theorem phaseBranch_measurable : Measurable P.phaseBranch :=
  measurable_const.piecewise measurableSet_Iio measurable_const

theorem phaseAdvance_measurable : Measurable P.phaseAdvance := by
  apply Measurable.piecewise measurableSet_Iio <;> fun_prop

theorem phaseAdvance_mem {y : ℝ} (hy : y ∈ Ico (0:ℝ) 1) :
    P.phaseAdvance y ∈ Ico (0:ℝ) 1 := by
  by_cases h : y < P.cut
  · rw [phaseAdvance, if_pos h]
    exact ⟨div_nonneg hy.1 P.cut_pos.le, (div_lt_iff₀ P.cut_pos).mpr (by simpa using h)⟩
  · rw [phaseAdvance, if_neg h]
    refine ⟨div_nonneg (sub_nonneg.mpr (le_of_not_gt h)) P.p_pos.le, (div_lt_iff₀ P.p_pos).mpr ?_⟩
    change y-(1-P.p) < 1*P.p
    linarith only [hy.2]

theorem phaseInsert_mem (b : Bool) {y : ℝ} (hy : y ∈ Ico (0:ℝ) 1) :
    P.phaseInsert b y ∈ Ico (0:ℝ) 1 := by
  cases b
  · change 0 ≤ 0+P.cut*y ∧ 0+P.cut*y < 1
    rw [zero_add]
    exact ⟨mul_nonneg P.cut_pos.le hy.1,
      (mul_lt_mul_of_pos_left hy.2 P.cut_pos).trans (by simpa using P.cut_lt_one)⟩
  · change 0 ≤ P.cut+P.p*y ∧ P.cut+P.p*y < 1
    refine ⟨add_nonneg P.cut_pos.le (mul_nonneg P.p_pos.le hy.1),?_⟩
    have h := mul_lt_mul_of_pos_left hy.2 P.p_pos
    unfold cut
    linarith only [h]

theorem phaseBranch_insert (b : Bool) {y : ℝ} (hy : y ∈ Ico (0:ℝ) 1) :
    P.phaseBranch (P.phaseInsert b y) = b := by
  cases b
  · have h : P.phaseInsert false y < P.cut := by
      change 0+P.cut*y < P.cut
      simpa using mul_lt_mul_of_pos_left hy.2 P.cut_pos
    exact if_pos h
  · have h : ¬ P.phaseInsert true y < P.cut := by
      change ¬ P.cut+P.p*y < P.cut
      exact not_lt_of_ge (le_add_of_nonneg_right (mul_nonneg P.p_pos.le hy.1))
    exact if_neg h

theorem phaseAdvance_insert (b : Bool) {y : ℝ} (hy : y ∈ Ico (0:ℝ) 1) :
    P.phaseAdvance (P.phaseInsert b y) = y := by
  have h := P.phaseBranch_insert b hy
  cases b
  · have hb : P.phaseInsert false y < P.cut := by
      by_contra hn
      rw [phaseBranch,if_neg hn] at h
      contradiction
    rw [phaseAdvance,if_pos hb]
    change (0+P.cut*y)/P.cut = y
    simp [P.cut_pos.ne']
  · have hb : ¬ P.phaseInsert true y < P.cut := by
      intro hh
      rw [phaseBranch,if_pos hh] at h
      contradiction
    rw [phaseAdvance,if_neg hb]
    change (P.cut+P.p*y-P.cut)/P.p=y
    field_simp [P.p_pos.ne'] <;> ring

theorem phaseInsert_branch_advance (y : ℝ) :
    P.phaseInsert (P.phaseBranch y) (P.phaseAdvance y) = y := by
  by_cases h : y < P.cut
  · rw [phaseAdvance,phaseBranch,if_pos h,if_pos h]
    change 0+P.cut*(y/P.cut)=y
    field_simp [P.cut_pos.ne'] <;> ring
  · rw [phaseAdvance,phaseBranch,if_neg h,if_neg h]
    change P.cut+P.p*((y-P.cut)/P.p)=y
    field_simp [P.p_pos.ne'] <;> ring

def phaseAddress (y : ℝ) : Address := fun n => P.phaseBranch (P.phaseAdvance^[n] y)

theorem phaseAddress_measurable : Measurable P.phaseAddress :=
  measurable_pi_iff.mpr (fun _ => P.phaseBranch_measurable.comp (P.phaseAdvance_measurable.iterate _))

theorem phaseAddress_tail (y : ℝ) :
    tailAddress 1 (P.phaseAddress y) = P.phaseAddress (P.phaseAdvance y) := by
  funext i
  change P.phaseBranch (P.phaseAdvance^[1+i] y) = P.phaseBranch (P.phaseAdvance^[i] (P.phaseAdvance y))
  rw [Nat.add_comm 1 i,Function.iterate_succ_apply]

def phaseWordMap : List Bool → ℝ → ℝ
  | [], y => y
  | b::w, y => P.phaseInsert b (phaseWordMap w y)

def phaseWordWidth : List Bool → ℝ
  | [] => 1
  | b::w => P.phaseWidth b * phaseWordWidth w

theorem phaseWordWidth_pos (w : List Bool) : 0<P.phaseWordWidth w := by
  induction w with
  | nil => exact zero_lt_one
  | cons b w ih => exact mul_pos (P.phaseWidth_pos b) ih

theorem phaseWordMap_mem (w : List Bool) {y : ℝ} (hy : y ∈ Ico (0:ℝ) 1) :
    P.phaseWordMap w y ∈ Ico (0:ℝ) 1 := by
  induction w with
  | nil => exact hy
  | cons b w ih => exact P.phaseInsert_mem b ih

theorem phaseWordMap_affine (w : List Bool) (y : ℝ) :
    P.phaseWordMap w y = P.phaseWordMap w 0 + P.phaseWordWidth w*y := by
  induction w with
  | nil => simp [phaseWordMap,phaseWordWidth]
  | cons b w ih =>
    simp only [phaseWordMap,phaseInsert,phaseWordWidth,ih]
    ring

theorem phaseWordMap_image (w : List Bool) :
    P.phaseWordMap w '' Ico (0:ℝ) 1 =
      Ico (P.phaseWordMap w 0) (P.phaseWordMap w 0+P.phaseWordWidth w) := by
  let a := P.phaseWordMap w 0
  let D := P.phaseWordWidth w
  have hD : 0<D := P.phaseWordWidth_pos w
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [P.phaseWordMap_affine w y]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hD.le hy.1),
      add_lt_add_of_le_of_lt le_rfl ((mul_lt_mul_of_pos_left hy.2 hD).trans_eq (mul_one D))⟩
  · intro hz
    have h₁ : a≤z := hz.1
    have h₂ : z<a+D := hz.2
    refine ⟨(z-a)/D,⟨div_nonneg (sub_nonneg.mpr h₁) hD.le,
      (div_lt_iff₀ hD).mpr (by linarith only [h₂])⟩,?_⟩
    rw [P.phaseWordMap_affine]
    change a+D*((z-a)/D)=z
    field_simp
    ring

theorem phaseCylinder_exact (w : List Bool) :
    (P.phaseAddress ⁻¹' Strips.addressCylinder w) ∩ Ico (0:ℝ) 1 =
      P.phaseWordMap w '' Ico (0:ℝ) 1 := by
  induction w with
  | nil =>
    ext y
    simp [Strips.addressCylinder,prefixWord,phaseWordMap]
  | cons b w ih =>
    ext z
    constructor
    · rintro ⟨hz,hy⟩
      change prefixWord ((b::w).length) (P.phaseAddress z) = b::w at hz
      simp only [List.length_cons,prefixWord,phaseAddress_tail,List.cons.injEq] at hz
      have hb : P.phaseBranch z = b := hz.1
      have hp : P.phaseAdvance z ∈ (P.phaseAddress ⁻¹' Strips.addressCylinder w) ∩ Ico (0:ℝ) 1 :=
        ⟨hz.2,P.phaseAdvance_mem hy⟩
      rw [ih] at hp
      obtain ⟨y,hy',he⟩ := hp
      refine ⟨y,hy',?_⟩
      change P.phaseInsert b (P.phaseWordMap w y) = z
      rw [he,← hb,P.phaseInsert_branch_advance]
    · rintro ⟨y,hy,rfl⟩
      let z := P.phaseWordMap w y
      have hz : z ∈ Ico (0:ℝ) 1 := P.phaseWordMap_mem w hy
      have hp : z ∈ (P.phaseAddress ⁻¹' Strips.addressCylinder w) ∩ Ico (0:ℝ) 1 := by
        rw [ih]
        exact ⟨y,hy,rfl⟩
      refine ⟨?_, P.phaseInsert_mem b hz⟩
      change prefixWord ((b::w).length) (P.phaseAddress (P.phaseInsert b z)) = b::w
      simp only [List.length_cons,prefixWord,phaseAddress_tail,List.cons.injEq,
        P.phaseAdvance_insert b hz]
      exact ⟨P.phaseBranch_insert b hz,hp.1⟩

/-- The angular itinerary of Lebesgue phases has exactly the branch
product mass on every finite prefix cylinder. -/
theorem phaseCylinder_mass (w : List Bool) :
    phaseLaw (P.phaseAddress ⁻¹' Strips.addressCylinder w) =
      ENNReal.ofReal (P.phaseWordWidth w) := by
  rw [phaseLaw,Measure.restrict_apply (P.phaseAddress_measurable
    (Strips.addressCylinder_measurable w)),P.phaseCylinder_exact,P.phaseWordMap_image,Real.volume_Ico]
  congr 1
  ring

theorem phasePrefix_info (x : Address) (n : ℕ) :
    ((prefixWord n x).map P.info).sum = walk P.info x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixWord_append,List.map_append,List.sum_append,ih,walk]
    simp [prefixWord,tailAddress]

theorem phaseWordWidth_eq_exp (w : List Bool) :
    P.phaseWordWidth w = exp (-(w.map P.info).sum) := by
  induction w with
  | nil => simp [phaseWordWidth]
  | cons i w ih =>
    rw [phaseWordWidth,List.map_cons,List.sum_cons,neg_add,exp_add,← ih]
    congr 1
    cases i
    · change P.cut = exp (-(-log (1-P.p)))
      rw [neg_neg]
      exact (exp_log P.cut_pos).symm
    · change P.p = exp (-(-log P.p))
      rw [neg_neg,exp_log P.p_pos]

theorem phaseCylinder_mass_matches_addressLaw (w : List Bool) :
    phaseLaw (P.phaseAddress ⁻¹' Strips.addressCylinder w) = P.addressLaw (Strips.addressCylinder w) := by
  let x : Address := fun i => w[i]?.getD false
  have hw : prefixWord w.length x = w := by
    apply List.ext_getElem (prefixWord_length _ _)
    intro i h₁ h₂
    rw [prefixWord_getElem]
    simp [x,List.getElem?_eq_getElem h₂]
  have hx : x ∈ Strips.addressCylinder w := hw
  have hp := Strips.addressCylinder_pos P w
  have hr : 0 < P.addressLaw.real (Strips.addressCylinder w) :=
    ENNReal.toReal_pos hp (measure_ne_top _ _)
  have he : (w.map P.info).sum = walk P.info x w.length :=
    (congrArg (fun v : List Bool => (v.map P.info).sum) hw.symm).trans (P.phasePrefix_info x _)
  rw [P.phaseCylinder_mass,P.phaseWordWidth_eq_exp,he,← Strips.cylinder_information P hx,neg_neg,exp_log hr]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

#print axioms phaseCylinder_mass_matches_addressLaw
#print axioms phaseCylinder_mass

end Params
end
end FOY
