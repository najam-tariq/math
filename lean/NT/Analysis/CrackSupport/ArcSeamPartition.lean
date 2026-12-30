import NT.Analysis.CrackSupport.PlanarCollar

open Set Filter
open scoped Topology ContDiff

namespace MumfordShah
noncomputable section

/-- Restrict a physical arc to a nondegenerate closed parameter subinterval
and rescale it back to the archive's unit parameter interval. -/
def Arc.subarc (γ : Arc) {a b : ℝ} (ha : 0≤a) (hab : a<b) (hb : b≤1) : Arc where
  map t := γ.map (a+(b-a)*t)
  imageWithin t ht := γ.imageWithin ⟨by
    have h := mul_nonneg (sub_nonneg.mpr hab.le) ht.1
    linarith only [h,ha],by
    have h := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hab.le)
    linarith only [h,hb]⟩
  continuous := γ.continuous.comp (by fun_prop) (fun t ht => by
    constructor
    · have h := mul_nonneg (sub_nonneg.mpr hab.le) ht.1
      linarith only [h,ha]
    · have h := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hab.le)
      linarith only [h,hb])
  smoothInterior := γ.smoothInterior.comp (by fun_prop) (fun t ht => by
    constructor
    · have h := mul_pos (sub_pos.mpr hab) ht.1
      linarith only [h,ha]
    · have h := mul_lt_mul_of_pos_left ht.2 (sub_pos.mpr hab)
      linarith only [h,hb])
  regularInterior := by
    intro t ht
    let z := a+(b-a)*t
    have hz : z ∈ Ioo (0:ℝ) 1 := by
      have h1 := mul_pos (sub_pos.mpr hab) ht.1
      have h2 := mul_lt_mul_of_pos_left ht.2 (sub_pos.mpr hab)
      exact ⟨by dsimp [z]; linarith only [h1,ha],by dsimp [z]; linarith only [h2,hb]⟩
    have hDiff := (γ.smoothInterior.differentiableOn one_ne_zero z hz).differentiableAt
      (isOpen_Ioo.mem_nhds hz)
    have hLin : HasDerivAt (fun t : ℝ => a+(b-a)*t) (b-a) t := by
      simpa using (((hasDerivAt_id t).const_mul (b-a)).const_add a)
    have he := hDiff.hasDerivAt.scomp t hLin
    change HasDerivAt (fun t => γ.map (a+(b-a)*t)) ((b-a) • deriv γ.map z) t at he
    rw [he.deriv]
    exact smul_ne_zero (sub_pos.mpr hab).ne' (γ.regularInterior z hz)
  injective := by
    intro s hs t ht he
    have hMem (x : ℝ) (hx : x ∈ Icc 0 1) : a+(b-a)*x ∈ Icc (0:ℝ) 1 := by
      have h1 := mul_nonneg (sub_nonneg.mpr hab.le) hx.1
      have h2 := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hab.le)
      exact ⟨by linarith only [h1,ha],by linarith only [h2,hb]⟩
    have h := γ.injective (hMem s hs) (hMem t ht) he
    have h' : (b-a)*s=(b-a)*t := by linarith only [h]
    exact (mul_left_cancel₀ (sub_pos.mpr hab).ne' h')

theorem Arc.subarc_image_Icc (γ : Arc) {a b : ℝ} (ha : 0≤a) (hab : a<b) (hb : b≤1) :
    (γ.subarc ha hab hb).map '' Icc (0:ℝ) 1 = γ.map '' Icc a b := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨a+(b-a)*t,?_,rfl⟩
    have h1 := mul_nonneg (sub_nonneg.mpr hab.le) ht.1
    have h2 := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hab.le)
    exact ⟨by linarith only [h1],by linarith only [h2]⟩
  · rintro ⟨t,ht,rfl⟩
    let x := (t-a)/(b-a)
    have h1 : 0≤x := div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le)
    have h2 : x≤1 := (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith only [ht.2])
    have he : a+(b-a)*x=t := by
      dsimp only [x]
      field_simp [(sub_pos.mpr hab).ne']
      ring
    exact ⟨x,⟨h1,h2⟩,congrArg γ.map he⟩

theorem Arc.subarc_image_Ioo (γ : Arc) {a b : ℝ} (ha : 0≤a) (hab : a<b) (hb : b≤1) :
    (γ.subarc ha hab hb).map '' Ioo (0:ℝ) 1 = γ.map '' Ioo a b := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨a+(b-a)*t,?_,rfl⟩
    have h1 := mul_pos (sub_pos.mpr hab) ht.1
    have h2 := mul_lt_mul_of_pos_left ht.2 (sub_pos.mpr hab)
    exact ⟨by linarith only [h1],by linarith only [h2]⟩
  · rintro ⟨t,ht,rfl⟩
    let x := (t-a)/(b-a)
    have h1 : 0<x := div_pos (sub_pos.mpr ht.1) (sub_pos.mpr hab)
    have h2 : x<1 := (div_lt_iff₀ (sub_pos.mpr hab)).mpr (by linarith only [ht.2])
    have he : a+(b-a)*x=t := by
      dsimp only [x]
      field_simp [(sub_pos.mpr hab).ne']
      ring
    exact ⟨x,⟨h1,h2⟩,congrArg γ.map he⟩

def Arc.seamParameters (γ : Arc) (j : ℕ) : Set ℝ :=
  {t ∈ Icc (0:ℝ) 1 | coordCLM 0 (γ.map t)=testLeft j ∨ coordCLM 0 (γ.map t)=testRight j}

/-- A supported arc can meet either vertical seam only at its top or
bottom point. Boundary excursions can occur, so the argument counts
actual parameters rather than assuming the arc is confined to one side. -/
theorem supported_arc_seam_point (P : AdmissiblePair) (hs : SupportedIncludingEquality fixedImage 1 P)
    (j : ℕ) (i : Fin P.cracks.count) (right : Bool)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : coordCLM 0 ((P.cracks.arc i).map t)=siteSeam j right) :
    (P.cracks.arc i).map t=point (siteSeam j right) 0 ∨
      (P.cracks.arc i).map t=point (siteSeam j right) 1 := by
  let γ := P.cracks.arc i
  obtain ⟨⟨x,y⟩,hxy⟩ := pointEquiv.surjective (γ.map t)
  change point x y=γ.map t at hxy
  change coordCLM 0 (γ.map t) = _ at hx
  rw [← hxy,point_coord_zero] at hx
  subst x
  have hSq : point (siteSeam j right) y ∈ closedSquare := hxy ▸ γ.imageWithin ht
  have hy : y ∈ Icc (0:ℝ) 1 := hSq.2
  by_cases h0 : y=0
  · exact Or.inl (by rw [← hxy,h0])
  by_cases h1 : y=1
  · exact Or.inr (by rw [← hxy,h1])
  have hy' : y ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hy.1 (Ne.symm h0),lt_of_le_of_ne hy.2 h1⟩
  have hcol : siteSeam j right ∈ siteCollar j right := by
    have hr := radius_pos j
    exact ⟨by linarith only [hr],by linarith only [hr]⟩
  have hI := P.intact_on_supported_collar hs hcol hy'
  have hcut : point (siteSeam j right) y ∈ P.cracks.cut :=
    ⟨hI.1,Or.inr (mem_iUnion.mpr ⟨i,t,ht,hxy.symm⟩)⟩
  exact (hI.2 hcut).elim

theorem supported_arc_seamParameters_finite (P : AdmissiblePair)
    (hs : SupportedIncludingEquality fixedImage 1 P) (j : ℕ) (i : Fin P.cracks.count) :
    ((P.cracks.arc i).seamParameters j).Finite := by
  let γ := P.cracks.arc i
  let K : Set Plane := {point (testLeft j) 0,point (testLeft j) 1,point (testRight j) 0,point (testRight j) 1}
  have hK : K.Finite :=
    (finite_singleton _).insert _ |>.insert _ |>.insert _
  have hImg : γ.map '' γ.seamParameters j ⊆ K := by
    rintro z ⟨t,⟨ht,hx⟩,rfl⟩
    rcases hx with h|h
    · have he := supported_arc_seam_point P hs j i false ht h
      rcases he with he|he
      · rw [he]; exact mem_insert _ _
      · rw [he]; exact mem_insert_of_mem _ (mem_insert _ _)
    · have he := supported_arc_seam_point P hs j i true ht h
      rcases he with he|he
      · rw [he]; exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _))
      · rw [he]; exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
  exact (hK.subset hImg).of_finite_image (γ.injective.mono fun _ ht => ht.1)

/-- Ordered splitting parameters including both endpoints and exactly
the seam-crossing parameters in the interior. -/
structure ArcSeamPartition (γ : Arc) (j : ℕ) where
  n : ℕ
  t : Fin (n+1) → ℝ
  strict : StrictMono t
  paths : ∀ i, t i ∈ Icc (0:ℝ) 1
  first : t 0 = 0
  last : t (Fin.last n) = 1
  range_eq : range t = insert 0 (insert 1 (γ.seamParameters j))

theorem supported_arc_has_seamPartition (P : AdmissiblePair)
    (hs : SupportedIncludingEquality fixedImage 1 P) (j : ℕ) (i : Fin P.cracks.count) :
    Nonempty (ArcSeamPartition (P.cracks.arc i) j) := by
  classical
  let γ := P.cracks.arc i
  let K := insert 0 (insert 1 (γ.seamParameters j))
  have hK : K.Finite := (supported_arc_seamParameters_finite P hs j i).insert 1 |>.insert 0
  let s := hK.toFinset
  have h0 : 0 ∈ s := hK.mem_toFinset.mpr (mem_insert _ _)
  have h1 : 1 ∈ s := hK.mem_toFinset.mpr (mem_insert_of_mem _ (mem_insert _ _))
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨0,h0⟩)
  let t : Fin (n+1) → ℝ := s.orderEmbOfFin hn
  have hRange : range t=K := (Finset.range_orderEmbOfFin s hn).trans hK.coe_toFinset
  have hMono := (s.orderEmbOfFin hn).strictMono
  have hI (k : Fin (n+1)) : t k ∈ Icc (0:ℝ) 1 := by
    have he : t k ∈ K := hRange ▸ mem_range_self k
    rcases he with h|h
    · change t k=0 at h
      rw [h]
      exact ⟨le_rfl,zero_le_one⟩
    rcases h with h|h
    · change t k=1 at h
      rw [h]
      exact ⟨zero_le_one,le_rfl⟩
    · exact h.1
  have h0' : (0:ℝ) ∈ range t := hRange.symm ▸ hK.mem_toFinset.mp h0
  have h1' : (1:ℝ) ∈ range t := hRange.symm ▸ hK.mem_toFinset.mp h1
  obtain ⟨k0,hk0⟩ := h0'
  obtain ⟨k1,hk1⟩ := h1'
  refine ⟨⟨n,t,hMono,hI,?_,?_,hRange⟩⟩
  · have h : t 0 ≤ t k0 := hMono.monotone (Fin.zero_le k0)
    exact le_antisymm (hk0 ▸ h) (hI 0).1
  · have h : t k1 ≤ t (Fin.last n) := hMono.monotone (Fin.le_last k1)
    exact le_antisymm (hI (Fin.last n)).2 (hk1 ▸ h)

theorem ArcSeamPartition.no_seam_inside {γ : Arc} {j : ℕ} (D : ArcSeamPartition γ j)
    (i : Fin D.n) {t : ℝ} (ht : t ∈ Ioo (D.t i.castSucc) (D.t i.succ)) :
    coordCLM 0 (γ.map t) ≠ testLeft j ∧ coordCLM 0 (γ.map t) ≠ testRight j := by
  have hOut : t ∉ range D.t := by
    rintro ⟨k,rfl⟩
    obtain ⟨h1,h2⟩ := ht
    have h1' := D.strict.lt_iff_lt.mp h1
    have h2' := D.strict.lt_iff_lt.mp h2
    simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at h1' h2'
    omega
  have hI : t ∈ Icc (0:ℝ) 1 :=
    ⟨(D.paths _).1.trans ht.1.le,ht.2.le.trans (D.paths _).2⟩
  constructor
  · intro h
    exact hOut (D.range_eq.symm ▸ mem_insert_of_mem _ (mem_insert_of_mem _ ⟨hI,Or.inl h⟩))
  · intro h
    exact hOut (D.range_eq.symm ▸ mem_insert_of_mem _ (mem_insert_of_mem _ ⟨hI,Or.inr h⟩))

#print axioms Arc.subarc_image_Icc
#print axioms Arc.subarc_image_Ioo
#print axioms supported_arc_seamParameters_finite
#print axioms supported_arc_has_seamPartition
#print axioms ArcSeamPartition.no_seam_inside

end
end MumfordShah
