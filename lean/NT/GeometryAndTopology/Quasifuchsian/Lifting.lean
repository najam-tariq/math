import NT.GeometryAndTopology.Quasifuchsian.Surface

namespace FGProduct

open Set Filter Topology Matrix
open scoped MatrixGroups

abbrev SL := SL(2, ℂ)
abbrev PS := PSL(2, ℂ)

def project : SL →* PS := QuotientGroup.mk' (Subgroup.center SL)

theorem project_surjective : Function.Surjective project := QuotientGroup.mk'_surjective _
theorem project_continuous : Continuous project := QuotientGroup.continuous_mk
theorem project_openQuotient : IsOpenQuotientMap project := QuotientGroup.isOpenQuotientMap_mk

theorem bracket_center_left {G : Type*} [Group G] (a b d : G)
    (hd : d ∈ Subgroup.center G) : bracket (d*a) b = bracket a b := by
  have hc : d*(a*b*a⁻¹)=(a*b*a⁻¹)*d := (Subgroup.mem_center_iff.mp hd _).symm
  unfold bracket
  calc
    _ = d*(a*b*a⁻¹)*d⁻¹*b⁻¹ := by group
    _ = _ := by rw [hc,mul_assoc (a*b*a⁻¹),mul_inv_cancel,mul_one]

theorem bracket_swap {G : Type*} [Group G] (a b : G) :
    bracket a b = (bracket b a)⁻¹ := by unfold bracket; group

theorem bracket_center_right {G : Type*} [Group G] (a b d : G)
    (hd : d ∈ Subgroup.center G) : bracket a (d*b) = bracket a b := by
  rw [bracket_swap a (d*b),bracket_center_left _ _ _ hd,← bracket_swap]

theorem bracket_lift_independent {a b x y : SL}
    (hx : project a = project x) (hy : project b = project y) :
    bracket a b = bracket x y := by
  have hcx : a/x ∈ Subgroup.center SL := QuotientGroup.eq_iff_div_mem.mp hx
  have hcy : b/y ∈ Subgroup.center SL := QuotientGroup.eq_iff_div_mem.mp hy
  calc
    _ = bracket ((a/x)*x) ((b/y)*y) := by simp [div_eq_mul_inv,mul_assoc]
    _ = _ := by rw [bracket_center_left _ _ _ hcx,bracket_center_right _ _ _ hcy]

abbrev projectedTuple : (Fin 4 → SL) → (Fin 4 → PS) := Pi.map (fun _ => project)

theorem tuple_projection_open : IsOpenMap projectedTuple :=
  (IsOpenQuotientMap.piMap (fun _ => project_openQuotient)).isOpenMap

theorem tuple_projection_surjective : Function.Surjective projectedTuple :=
  (IsOpenQuotientMap.piMap (fun _ => project_openQuotient)).surjective

theorem boundary_lift_independent {a b : Fin 4 → SL} (h : projectedTuple a = projectedTuple b) :
    boundary a = boundary b := by
  unfold boundary
  rw [bracket_lift_independent (congrFun h 0) (congrFun h 1),
    bracket_lift_independent (congrFun h 2) (congrFun h 3)]

theorem lifted_boundary_central {a : Fin 4 → SL} {r : Rep PS} (h : projectedTuple a = r.val) :
    boundary a ∈ Subgroup.center SL := by
  apply (QuotientGroup.eq_one_iff _).mp
  change project (boundary a) = 1
  have hh := boundary_map project a
  exact hh.symm.trans ((congrArg boundary h).trans r.property)

noncomputable def boundaryTrace (a : Fin 4 → SL) : ℝ := (trace (boundary a).val).re

theorem boundaryTrace_continuous : Continuous boundaryTrace := by
  have hB : Continuous (@boundary SL _) := by unfold boundary bracket; fun_prop
  have hT : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => (trace m).re) := by
    simp only [Matrix.trace_fin_two]
    fun_prop
  exact hT.comp (continuous_subtype_val.comp hB)

theorem center_sign (x : SL) (h : x ∈ Subgroup.center SL) :
    (x=1 ∧ (trace x.val).re=2) ∨ (x≠1 ∧ (trace x.val).re = -2) := by
  obtain ⟨s,hs,hx⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
  have h2 : s^2=1 := by simpa using hs
  have hf : (s-1)*(s+1)=0 := by linear_combination h2
  rcases mul_eq_zero.mp hf with e|e
  · have he : s=1 := sub_eq_zero.mp e
    have hI : x=1 := by
      apply Subtype.ext
      rw [← hx,he,map_one]
      rfl
    exact Or.inl ⟨hI,by norm_num [hI,Matrix.trace_fin_two]⟩
  · have he : s = -1 := by linear_combination e
    have ht : (trace x.val).re = -2 := by rw [← hx,he]; norm_num [Matrix.trace_fin_two]
    refine Or.inr ⟨?_,ht⟩
    intro hI
    rw [hI] at ht
    norm_num [Matrix.trace_fin_two] at ht

theorem central_boundary_iff_positive (x : SL) (h : x ∈ Subgroup.center SL) :
    x=1 ↔ 0 < (trace x.val).re := by
  rcases center_sign x h with ⟨e,g⟩|⟨e,g⟩
  · rw [g]; simp [e]
  · rw [g]; simp [e]

theorem noncentral_sign_iff_negative (x : SL) (h : x ∈ Subgroup.center SL) :
    x≠1 ↔ (trace x.val).re < 0 := by
  rcases center_sign x h with ⟨e,g⟩|⟨e,g⟩
  · rw [g]; simp [e]
  · rw [g]; simp [e]

def LiftableRep : Set (Rep PS) := {r | ∃ a : Rep SL, a.post project = r}

theorem liftable_iff_image_positive (r : Rep PS) :
    r ∈ LiftableRep ↔ r.val ∈ projectedTuple '' {a | 0 < boundaryTrace a} := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨a.val,?_,rfl⟩
    change 0 < (trace (boundary a.val).val).re
    rw [a.property]
    norm_num [Matrix.trace_fin_two]
  · rintro ⟨a,ha,he⟩
    have hb : boundary a = 1 := (central_boundary_iff_positive _ (lifted_boundary_central he)).2 ha
    exact ⟨⟨a,hb⟩,Subtype.ext he⟩

theorem nonliftable_iff_image_negative (r : Rep PS) :
    r ∉ LiftableRep ↔ r.val ∈ projectedTuple '' {a | boundaryTrace a < 0} := by
  constructor
  · intro hr
    obtain ⟨a,he⟩ := tuple_projection_surjective r.val
    refine ⟨a,?_,he⟩
    apply (noncentral_sign_iff_negative _ (lifted_boundary_central he)).1
    exact fun hb => hr ⟨⟨a,hb⟩,Subtype.ext he⟩
  · rintro ⟨a,hn,he⟩ ⟨b,hb⟩
    have hb' : projectedTuple b.val = r.val := congrArg Subtype.val hb
    have hb0 : boundary a = 1 := (boundary_lift_independent (he.trans hb'.symm)).trans b.property
    change (trace (boundary a).val).re < 0 at hn
    rw [hb0] at hn
    norm_num [Matrix.trace_fin_two] at hn

theorem LiftableRep_open : IsOpen LiftableRep := by
  have ho : IsOpen {a : Fin 4 → SL | 0 < boundaryTrace a} :=
    isOpen_lt continuous_const boundaryTrace_continuous
  have h := tuple_projection_open _ ho
  convert h.preimage (continuous_subtype_val : Continuous (Subtype.val : Rep PS → _)) using 1
  ext r
  exact liftable_iff_image_positive r

theorem LiftableRep_closed : IsClosed LiftableRep := by
  apply isOpen_compl_iff.mp
  have ho : IsOpen {a : Fin 4 → SL | boundaryTrace a < 0} :=
    isOpen_lt boundaryTrace_continuous continuous_const
  have h := tuple_projection_open _ ho
  convert h.preimage (continuous_subtype_val : Continuous (Subtype.val : Rep PS → _)) using 1
  ext r
  exact nonliftable_iff_image_negative r

theorem liftable_conjugated {r : Rep PS} (h : r ∈ LiftableRep) (g : PS) :
    r.conjugated g ∈ LiftableRep := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨s,rfl⟩ := project_surjective g
  refine ⟨a.conjugated s,?_⟩
  subst r
  apply Subtype.ext; funext i
  change project (conj s (a.val i)) = conj (project s) (project (a.val i))
  simp [conj]

theorem liftable_iff_conj (r : Rep PS) (g : PS) :
    r.conjugated g ∈ LiftableRep ↔ r ∈ LiftableRep := by
  refine ⟨fun h => ?_,fun h => liftable_conjugated h g⟩
  have he := liftable_conjugated h g⁻¹
  rwa [Rep.conjugated_comp,inv_mul_cancel,Rep.conjugated_one] at he

def Liftable : Set (Orbit PS) := cl '' LiftableRep

@[simp] theorem liftable_cl (r : Rep PS) : cl r ∈ Liftable ↔ r∈LiftableRep := by
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨g,he⟩ := cl_eq.mp h
    rw [← he]
    exact liftable_conjugated ha g
  · exact mem_image_of_mem _

theorem Liftable_clopen : IsClopen Liftable := by
  constructor
  · apply isOpen_compl_iff.mp
    apply cl_isQuotient.isOpen_preimage.mp
    convert LiftableRep_closed.isOpen_compl using 1
    ext r
    simp [liftable_cl]
  · exact cl_open _ LiftableRep_open

/-- The connected liftable component is the image of the connected
determinant-one surface representation variety. -/
theorem Liftable_connected (h : IsConnected (Set.univ : Set (Rep SL))) : IsConnected Liftable := by
  have h' : Liftable = (fun a : Rep SL => cl (a.post project)) '' Set.univ := by
    ext r
    constructor
    · rintro ⟨v,⟨a,ha⟩,h⟩
      exact ⟨a,Set.mem_univ _,(congrArg cl ha).trans h⟩
    · rintro ⟨a,_,rfl⟩
      exact mem_image_of_mem cl ⟨a,rfl⟩
  rw [h']
  exact h.image _ (cl_continuous.comp (Rep.continuous_post project project_continuous)).continuousOn

#print axioms Liftable_clopen
#print axioms Liftable_connected

end FGProduct
