import NT.AlgebraicGeometry.CechCohomology.PolarGeometry
import NT.AlgebraicGeometry.CechCohomology.Covers

open Set Topology

namespace SerreFAC.Block
noncomputable section

def centeredBox (d l h : ℝ) : Set Cylinder :=
  {p | ‖p.val.1‖ < d ∧ p.val.2 ∈ Ioo l h}

def polarProduct (lo hi : ℝ) (u : Direction) (ε l h : ℝ) :
    Set ((Positive × Direction) × ℝ) :=
  (((Subtype.val : Positive → ℝ) ⁻¹' Ioo lo hi) ×ˢ Metric.ball u ε) ×ˢ Ioo l h

def polarBox (lo hi : ℝ) (u : Direction) (ε l h : ℝ) : Set Cylinder :=
  Subtype.val '' (polarCylinder ⁻¹' (Subtype.val ⁻¹' polarProduct lo hi u ε l h))

inductive Box : Set Cylinder → Prop
  | center (d l h : ℝ) (h₀ : 0<d) (h₁ : d<1) : Box (centeredBox d l h)
  | radial (lo hi : ℝ) (u : Direction) (ε l h : ℝ) (h₀ : 0<ε) (h₁ : ε<1) :
    Box (polarBox lo hi u ε l h)

theorem centeredBox_open (d l h : ℝ) : IsOpen (centeredBox d l h) := by
  have h₁ : IsOpen {p : Cylinder | ‖p.val.1‖<d} := isOpen_lt (by fun_prop) continuous_const
  have h₂ : IsOpen (Prod.snd ∘ (Subtype.val : Cylinder → (Plane×ℝ)) ⁻¹' Ioo l h) := by
    exact isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)
  exact h₁.inter h₂

theorem polarProduct_open (lo hi : ℝ) (u : Direction) (ε l h : ℝ) :
    IsOpen (polarProduct lo hi u ε l h) :=
  ((isOpen_Ioo.preimage continuous_subtype_val).prod Metric.isOpen_ball).prod isOpen_Ioo

theorem polarBox_open (lo hi : ℝ) (u : Direction) (ε l h : ℝ) :
    IsOpen (polarBox lo hi u ε l h) :=
  puncture_open.isOpenEmbedding_subtypeVal.isOpenMap _ <|
    ((polarProduct_open lo hi u ε l h).preimage continuous_subtype_val).preimage
      polarCylinder.continuous

theorem box_open {S : Set Cylinder} (h : Box S) : IsOpen S := by
  cases h with
  | center => apply centeredBox_open
  | radial => apply polarBox_open

theorem height_mem (z e : ℝ) (he : 0<e) : z∈Ioo (z-e) (z+e) := ⟨by linarith,by linarith⟩

theorem height_abs {z z₀ e : ℝ} (h : z ∈ Ioo (z₀-e) (z₀+e)) : |z-z₀|<e :=
  abs_lt.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem box_basis {S : Set Cylinder} (hs : IsOpen S) (y : Cylinder) (hy : y∈S) :
    ∃ V, Box V ∧ y∈V ∧ V⊆S := by
  by_cases hz : y.val.1=0
  · obtain ⟨r,hr,hrS⟩ := Metric.isOpen_iff.mp hs y hy
    let d := min (r/2) (1/2)
    have hd : 0<d := lt_min (by linarith) (by norm_num)
    have hdr : d<r := (min_le_left _ _).trans_lt (by linarith)
    have hd1 : d<1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨centeredBox d (y.val.2-d) (y.val.2+d),Box.center _ _ _ hd hd1,?_,?_⟩
    · exact ⟨by simpa only [hz,norm_zero] using hd,height_mem _ _ hd⟩
    · intro p hp
      apply hrS
      change max (dist p.val.1 y.val.1) (dist p.val.2 y.val.2)<r
      apply max_lt
      · rw [hz,dist_zero_right]
        exact hp.1.trans hdr
      · rw [Real.dist_eq]
        exact (height_abs hp.2).trans hdr
  · let y' : Punctured := ⟨y,hz⟩
    let p : ↥PolarRange := polarCylinder y'
    let V : Set ((Positive × Direction) × ℝ) :=
      Subtype.val '' (polarCylinder.symm ⁻¹' (Subtype.val ⁻¹' S))
    have hV : IsOpen V := polarRange_open.isOpenEmbedding_subtypeVal.isOpenMap _ <|
      (hs.preimage continuous_subtype_val).preimage polarCylinder.symm.continuous
    have hp : p.val∈V := by
      refine ⟨p,?_,rfl⟩
      change (polarCylinder.symm (polarCylinder y')).val∈S
      simpa only [Homeomorph.symm_apply_apply] using hy
    obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp hV p.val hp
    let d := min (r/2) (1/2)
    have hd : 0<d := lt_min (by linarith) (by norm_num)
    have hdr : d<r := (min_le_left _ _).trans_lt (by linarith)
    have hd1 : d<1 := (min_le_right _ _).trans_lt (by norm_num)
    let q := p.val
    let lo := q.1.1.val-d
    let hi := q.1.1.val+d
    let l := q.2-d
    let h := q.2+d
    refine ⟨polarBox lo hi q.1.2 d l h,Box.radial _ _ _ _ _ _ hd hd1,?_,?_⟩
    · exact ⟨y',⟨⟨height_mem _ _ hd,Metric.mem_ball_self hd⟩,height_mem _ _ hd⟩,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      let p' := polarCylinder x
      have hx' : p'.val∈polarProduct lo hi q.1.2 d l h := hx
      have hm : p'.val∈Metric.ball q r := by
        change max (max (dist p'.val.1.1 q.1.1) (dist p'.val.1.2 q.1.2)) (dist p'.val.2 q.2)<r
        apply max_lt
        · apply max_lt
          · change |p'.val.1.1.val-q.1.1.val| < r
            exact (height_abs hx'.1.1).trans hdr
          · exact (Metric.mem_ball.mp hx'.1.2).trans hdr
        · rw [Real.dist_eq]
          exact (height_abs hx'.2).trans hdr
      obtain ⟨z,hz,hEq⟩ := hrV hm
      have ht : z=p' := Subtype.ext hEq
      subst z
      change (polarCylinder.symm (polarCylinder x)).val∈S at hz
      simpa only [Homeomorph.symm_apply_apply] using hz

def cylinderBoxes : BoxBasis Cylinder where
  family := {S | Box S}
  open_box := box_open
  basis := fun h x hx => by
    obtain ⟨V,hB,hxV,hVS⟩ := box_basis h x hx
    exact ⟨V,hB,hxV,hVS⟩

#print axioms box_basis

end
end SerreFAC.Block
