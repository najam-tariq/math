import NT.AlgebraicGeometry.CechCohomology.PairSpace

open Set Topology ContinuousMap
open scoped unitInterval

namespace SerreFAC
namespace Block
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Cylinder := {x : Plane × ℝ // ‖x.1‖<2 ∧ x.2∈Ioo (-3:ℝ) 3}

def collar : Set Cylinder := {x | 1 < ‖x.val.1‖}

def fill (J : Set ℝ) : Set Cylinder := {x | x∈collar ∨ x.val.2∈J}

def B : Set Cylinder := fill (Ioo (1:ℝ) 3)
def C : Set Cylinder := fill (Ioo (-3:ℝ) (-1))
def Bplus : Set Cylinder := fill (Ioo (-(1/2):ℝ) 3)
def Cplus : Set Cylinder := fill (Ioo (-3:ℝ) (1/2))
def Aplus : Set Cylinder := fill (Ioo (-(1/2):ℝ) (1/2))

theorem collar_open : IsOpen collar := isOpen_lt continuous_const (by fun_prop)

theorem fill_open {J : Set ℝ} (hJ : IsOpen J) : IsOpen (fill J) :=
  collar_open.union (hJ.preimage (continuous_snd.comp continuous_subtype_val))

theorem fill_mono {J K : Set ℝ} (h : J⊆K) : fill J ⊆ fill K := by
  intro x hx
  exact hx.imp id (@h x.val.2)

def regions : Regions Cylinder where
  B := B
  C := C
  Bplus := Bplus
  Cplus := Cplus
  B_open := fill_open isOpen_Ioo
  C_open := fill_open isOpen_Ioo
  Bplus_open := fill_open isOpen_Ioo
  Cplus_open := fill_open isOpen_Ioo
  B_le := fill_mono (fun z hz => ⟨by linarith only [hz.1],hz.2⟩)
  C_le := fill_mono (fun z hz => ⟨hz.1,by linarith only [hz.2]⟩)

theorem fill_inter (J K : Set ℝ) : fill J ∩ fill K = fill (J ∩ K) := by
  ext x
  change (x∈collar ∨ _) ∧ (x∈collar ∨ _) ↔ x∈collar ∨ (_ ∧ _)
  tauto

@[simp] theorem fill_empty : fill ∅=collar := by ext x; simp [fill]

theorem B_inter_C : B ∩ C=collar := by
  unfold B C
  rw [fill_inter,Ioo_inter_Ioo]
  norm_num [Ioo_eq_empty_of_le]

theorem Bplus_inter_C : Bplus ∩ C=collar := by
  unfold Bplus C
  rw [fill_inter,Ioo_inter_Ioo]
  norm_num [Ioo_eq_empty_of_le]

theorem B_inter_Cplus : B ∩ Cplus=collar := by
  unfold B Cplus
  rw [fill_inter,Ioo_inter_Ioo]
  norm_num [Ioo_eq_empty_of_le]

theorem Bplus_inter_Cplus : Bplus ∩ Cplus=Aplus := by
  unfold Bplus Cplus Aplus
  rw [fill_inter,Ioo_inter_Ioo]
  norm_num

/-- A vertical contraction goes to a height in J, then a radial
contraction goes to the center of that horizontal disk. -/
theorem fill_contractible {J : Set ℝ} (hJ : Convex ℝ J)
    {z : ℝ} (hz : z∈J) (hz' : z∈Ioo (-3:ℝ) 3) : ContractibleSpace (↥(fill J)) := by
  let p : ↥(fill J) := ⟨⟨(0,z),by simpa using hz'⟩,Or.inr hz⟩
  let v : C(↥(fill J),↥(fill J)) :=
    ⟨fun x => ⟨⟨(x.val.val.1,z),⟨x.val.property.1,hz'⟩⟩,Or.inr hz⟩,by fun_prop⟩
  let vh : I × ↥(fill J) → Plane×ℝ := fun q =>
    (q.2.val.val.1,(1-q.1.val)*q.2.val.val.2+q.1.val*z)
  have cv : Continuous vh := by unfold vh; fun_prop
  have hvc (q : I × ↥(fill J)) : ‖(vh q).1‖<2 ∧ (vh q).2∈Ioo (-3:ℝ) 3 :=
    ⟨q.2.val.property.1,(convex_Ioo _ _) q.2.val.property.2 hz'
      (sub_nonneg.mpr q.1.property.2) q.1.property.1 (sub_add_cancel _ _)⟩
  have hvf (q : I × ↥(fill J)) : (⟨vh q,hvc q⟩:Cylinder)∈fill J := by
    rcases q.2.property with ha | hb
    · exact Or.inl ha
    · exact Or.inr (hJ hb hz (sub_nonneg.mpr q.1.property.2) q.1.property.1 (sub_add_cancel _ _))
  have hv : (ContinuousMap.id (↥(fill J))).Homotopic v := by
    refine ⟨⟨⟨fun q => ⟨⟨vh q,hvc q⟩,hvf q⟩,(cv.subtype_mk hvc).subtype_mk hvf⟩,?_,?_⟩⟩
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      simp [vh]
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      simp [vh,v]
  let rh : I × ↥(fill J) → Plane×ℝ := fun q =>
    ((1-q.1.val) • q.2.val.val.1,z)
  have cr : Continuous rh := by unfold rh; fun_prop
  have hrc (q : I × ↥(fill J)) : ‖(rh q).1‖<2 ∧ (rh q).2∈Ioo (-3:ℝ) 3 := by
    refine ⟨?_,hz'⟩
    dsimp [rh]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr q.1.property.2)]
    have h := mul_le_of_le_one_left (norm_nonneg q.2.val.val.1)
      (show 1-q.1.val≤1 by linarith only [q.1.property.1])
    exact h.trans_lt q.2.val.property.1
  have hrf (q : I × ↥(fill J)) : (⟨rh q,hrc q⟩:Cylinder)∈fill J := Or.inr hz
  have hr : v.Homotopic (ContinuousMap.const _ p) := by
    refine ⟨⟨⟨fun q => ⟨⟨rh q,hrc q⟩,hrf q⟩,(cr.subtype_mk hrc).subtype_mk hrf⟩,?_,?_⟩⟩
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      simp [rh,v]
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      simp [rh,p]
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨p,hv.trans hr⟩

theorem regions_contractible :
    ContractibleSpace (↥B) ∧ ContractibleSpace (↥C) ∧
      ContractibleSpace (↥Bplus) ∧ ContractibleSpace (↥Cplus) ∧ ContractibleSpace (↥Aplus) :=
  ⟨fill_contractible (convex_Ioo _ _) (z := 2) (by constructor <;> norm_num) (by constructor <;> norm_num),
   fill_contractible (convex_Ioo _ _) (z := -2) (by constructor <;> norm_num) (by constructor <;> norm_num),
   fill_contractible (convex_Ioo _ _) (z := 0) (by constructor <;> norm_num) (by constructor <;> norm_num),
   fill_contractible (convex_Ioo _ _) (z := 0) (by constructor <;> norm_num) (by constructor <;> norm_num),
   fill_contractible (convex_Ioo _ _) (z := 0) (by constructor <;> norm_num) (by constructor <;> norm_num)⟩

/-- For a polar rectangle the radial and height inequalities split
into two convex rectangles. If both parts are nonempty, their
intersection is nonempty and the union is star shaped. -/
theorem cut_rectangle_star {R Z J : Set ℝ} (hR : Convex ℝ R) (hZ : Convex ℝ Z)
    (hJ : Convex ℝ J)
    (hne : ((R ∩ Ioi 1) ×ˢ Z ∪ R ×ˢ (Z ∩ J)).Nonempty) :
    ∃ c, StarConvex ℝ c ((R ∩ Ioi 1) ×ˢ Z ∪ R ×ˢ (Z ∩ J)) := by
  have h₁ := (hR.inter (convex_Ioi (1:ℝ))).prod hZ
  have h₂ := hR.prod (hZ.inter hJ)
  by_cases hA : ((R ∩ Ioi 1) ×ˢ Z).Nonempty
  · by_cases hB : (R ×ˢ (Z ∩ J)).Nonempty
    · obtain ⟨p,hp⟩ := hA
      obtain ⟨q,hq⟩ := hB
      refine ⟨(p.1,q.2), StarConvex.union (h₁.starConvex ?_) (h₂.starConvex ?_)⟩
      · exact ⟨hp.1,hq.2.1⟩
      · exact ⟨hp.1.1,hq.2⟩
    · simp only [Set.not_nonempty_iff_eq_empty.mp hB,union_empty]
      obtain ⟨p,hp⟩ := hA
      exact ⟨p,h₁.starConvex hp⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hA,empty_union] at hne ⊢
    obtain ⟨p,hp⟩ := hne
    exact ⟨p,h₂.starConvex hp⟩

#print axioms fill_contractible
#print axioms cut_rectangle_star

end
end Block
end SerreFAC
