import NT.AlgebraicGeometry.CechCohomology.BoxIntersections

open Set Topology
open scoped Classical

namespace SerreFAC.Block
noncomputable section

def cutRect (R Z J : Set ℝ) : Set (ℝ×ℝ) := ((R∩Ioi 1)×ˢZ) ∪ (R×ˢ(Z∩J))

theorem cutRect_mem {R Z J : Set ℝ} {r z : ℝ} :
    (r,z)∈cutRect R Z J ↔ r∈R ∧ z∈Z ∧ (1<r ∨ z∈J) := by
  simp only [cutRect,mem_union,mem_prod,mem_inter_iff,mem_Ioi]
  tauto

def cutRectPolar (R Z J : Set ℝ) (K : Set Cap) : Set ↥PolarRange :=
  {q | (q.val.1.1.val,q.val.2)∈cutRect (R∩Ioo 0 2) (Z∩Ioo (-3) 3) J ∧ q.val.1.2∈capMeet K}

def cutRectFactors (R Z J : Set ℝ) (K : Set Cap) :
    ↥(cutRectPolar R Z J K) ≃ₜ
      ↥(cutRect (R∩Ioo 0 2) (Z∩Ioo (-3) 3) J) × ↥(capMeet K) where
  toFun := fun q => (⟨(q.val.val.1.1.val,q.val.val.2),q.property.1⟩,
    ⟨q.val.val.1.2,q.property.2⟩)
  invFun := fun q =>
    let h := cutRect_mem.mp q.1.property
    ⟨⟨((⟨q.1.val.1,h.1.2.1⟩,q.2.val),q.1.val.2),h.1.2.2,h.2.1.2⟩,
      q.1.property,q.2.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := by
    apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.prodMk
      · apply Continuous.subtype_mk
        fun_prop
      · fun_prop
    · fun_prop

theorem polar_cut_preimage {F : Finset (Set Cylinder)} (tr : PolarTrace (groupInter F)) (J : Set ℝ) :
    polarPut ⁻¹' (groupInter F∩fill J) = cutRectPolar tr.R tr.Z J tr.K := by
  ext q
  change (polarPut q∈groupInter F ∧ (polarPut q∈collar ∨ (polarPut q).val.2∈J)) ↔ _
  rw [tr.traces]
  change (_ ∧ (1<‖(polarPut q).val.1‖ ∨ (polarPut q).val.2∈J)) ↔ _
  rw [polarPut_norm,polarPut_height]
  change _ ↔ ((q.val.1.1.val,q.val.2)∈cutRect _ _ _ ∧ q.val.1.2∈capMeet tr.K)
  rw [cutRect_mem]
  have hr : q.val.1.1.val∈Ioo (0:ℝ) 2 := ⟨q.val.1.1.property,q.property.1⟩
  have hz : q.val.2∈Ioo (-3:ℝ) 3 := q.property.2
  simp only [mem_inter_iff,hr,hz,and_true]
  tauto

theorem centered_cut_preimage {F : Finset (Set Cylinder)} (hn : F.Nonempty)
    (hF : ∀ S∈F, Box S) (hP : ¬ HasRadial F) {T : Set (Plane×ℝ)}
    (he : groupInter F = Subtype.val ⁻¹' T) (J : Set ℝ) :
    groupInter F∩fill J = Subtype.val ⁻¹' ((T∩centerAmbient 2 (-3) 3)∩(univ×ˢJ)) := by
  have hsmall (x : Cylinder) (hx : x∈groupInter F) : ‖x.val.1‖ < 1 := by
    obtain ⟨S,hS⟩ := hn
    cases hF S hS with
    | center d l h hd₀ hd₁ =>
      have h := hx (centeredBox d l h) hS
      exact h.1.trans hd₁
    | radial r s a ε l h hd₀ hd₁ =>
      exact (hP ⟨r,s,a,ε,l,h,hd₀,hd₁,hS⟩).elim
  ext x
  change (x∈groupInter F ∧ (1<‖x.val.1‖ ∨ x.val.2∈J)) ↔
    ((x.val∈T ∧ x.val∈centerAmbient 2 (-3) 3) ∧ x.val∈(univ×ˢJ))
  have hx : x.val∈centerAmbient 2 (-3) 3 := by
    simp [centerAmbient,Metric.mem_ball,dist_zero_right,x.property.1,x.property.2]
  constructor
  · rintro ⟨h,h'⟩
    have hT : x.val∈T := by
      rw [he] at h
      exact h
    refine ⟨⟨hT,hx⟩,mem_univ _,?_⟩
    exact h'.resolve_left (not_lt_of_gt (hsmall x h))
  · rintro ⟨⟨h,_⟩,_,hJ⟩
    exact ⟨he.symm ▸ h,Or.inr hJ⟩

/-- Each nonempty intersection in the simultaneous good covers is
contractible. This includes the restriction to the annulus
(J = ∅), to the five filled regions, and to the whole cylinder. -/
theorem good_box_intersections (F : Finset (Set Cylinder)) (hn : F.Nonempty)
    (hF : ∀ S∈F, Box S) (J : Set ℝ) (hJ : Convex ℝ J)
    (hNon : (groupInter F∩fill J).Nonempty) : ContractibleSpace ↥(groupInter F∩fill J) := by
  by_cases hP : HasRadial F
  · obtain ⟨tr,hK,hsub⟩ := trace_punctured F hF hP
    let e := (polarPut_embedding.homeomorphOfSubsetRange
      (inter_subset_left.trans hsub : (groupInter F∩fill J) ⊆ range polarPut)).symm.trans
      (Homeomorph.setCongr (polar_cut_preimage tr J)) |>.trans (cutRectFactors tr.R tr.Z J tr.K)
    obtain ⟨x,hx⟩ := hNon
    let q := e ⟨x,hx⟩
    have hR := tr.radialConvex.inter (convex_Ioo (0:ℝ) 2)
    have hZ := tr.heightConvex.inter (convex_Ioo (-3:ℝ) 3)
    have h1 : (cutRect (tr.R∩Ioo 0 2) (tr.Z∩Ioo (-3) 3) J).Nonempty := ⟨q.1.val,q.1.property⟩
    obtain ⟨center,hstar⟩ := cut_rectangle_star hR hZ hJ h1
    letI : ContractibleSpace ↥(cutRect (tr.R∩Ioo 0 2) (tr.Z∩Ioo (-3) 3) J) :=
      hstar.contractibleSpace h1
    letI : ContractibleSpace ↥(capMeet tr.K) := capMeet_contractible hK ⟨q.2.val,q.2.property⟩
    exact e.contractibleSpace_iff.mpr inferInstance
  · obtain ⟨T,hT,he⟩ := all_center_repr F hF hP
    let S := (T∩centerAmbient 2 (-3) 3)∩((univ : Set Plane)×ˢJ)
    have hS : Convex ℝ S := (hT.inter (centerAmbient_convex _ _ _)).inter (convex_univ.prod hJ)
    have hEq : groupInter F∩fill J = Subtype.val ⁻¹' S :=
      centered_cut_preimage hn hF hP he J
    have hsub : S ⊆ range (Subtype.val : Cylinder → Plane×ℝ) := by
      intro x hx
      have h : x∈centerAmbient 2 (-3) 3 := hx.1.2
      exact ⟨⟨x,⟨(by simpa [dist_zero_right] using h.1),h.2⟩⟩,rfl⟩
    obtain ⟨x,hx⟩ := hNon
    have hxS : x.val∈S := by
      rw [hEq] at hx
      exact hx
    letI : ContractibleSpace ↥S := hS.contractibleSpace ⟨x.val,hxS⟩
    exact ((Homeomorph.setCongr hEq).trans
      (IsEmbedding.subtypeVal.homeomorphOfSubsetRange hsub)).contractibleSpace_iff.mpr inferInstance

#print axioms good_box_intersections

end
end SerreFAC.Block
