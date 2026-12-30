import NT.MetricGeometry.SparseBranches.FoldIncidence
import NT.MetricGeometry.SparseBranches.EdgeMeasure

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace SparseBranching
noncomputable section
attribute [local instance] Classical.propDecidable

def gridOpen (n : ℕ) (i : Fin (2^n)) : Set RealPosition :=
  {x | (i.val:ℝ)<(2:ℝ)^n*x.val ∧ (2:ℝ)^n*x.val<(i.val:ℝ)+1}

lemma gridOpen_measurable (n : ℕ) (i : Fin (2^n)) : MeasurableSet (gridOpen n i) :=
  (measurableSet_lt measurable_const (measurable_const.mul measurable_subtype_coe)).inter
    (measurableSet_lt (measurable_const.mul measurable_subtype_coe) measurable_const)

theorem gridOpen_excludes_grid (n : ℕ) (i : Fin (2^n)) (t : Position n) :
    dyadicPoint t∉gridOpen n i := by
  intro h
  have hp : (2:ℝ)^n≠0 := by positivity
  have hx : (2:ℝ)^n*(dyadicPoint t).val=(t.val:ℝ) := by
    change (2:ℝ)^n*((t.val:ℝ)/(2:ℝ)^n)=_
    field_simp
  change (i.val:ℝ)<(2:ℝ)^n*(dyadicPoint t).val ∧ (2:ℝ)^n*(dyadicPoint t).val<(i.val:ℝ)+1 at h
  rw [hx] at h
  have hl : i.val<t.val := by exact_mod_cast h.1
  have hu : t.val < i.val+1 := by exact_mod_cast h.2
  omega

lemma gridOpen_no_gluing (n : ℕ) (i : Fin (2^n)) {x : RealPosition} (hx : x∈gridOpen n i) :
    x∉gluedBase n := by
  intro hg
  obtain ⟨j,hj⟩ := mem_iUnion.mp hg
  obtain ⟨t,_,rfl⟩ := hj
  exact gridOpen_excludes_grid n i t hx

lemma gridOpen_no_old_gluing (n : ℕ) (i : Fin (2^(n+1))) {x : RealPosition}
    (hx : x∈gridOpen (n+1) i) : x∉gluedBase n := by
  intro hg
  obtain ⟨j,hj⟩ := mem_iUnion.mp hg
  exact gridOpen_no_gluing (n+1) i hx
    (mem_iUnion.mpr ⟨oldBit n j,by rwa [wormholeSet_old]⟩)

lemma gridOpen_unique {n : ℕ} {i j : Fin (2^n)} {x : RealPosition}
    (hi : x∈gridOpen n i) (hj : x∈gridOpen n j) : i=j := by
  by_contra! h
  change (i.val:ℝ)<(2:ℝ)^n*x.val ∧ (2:ℝ)^n*x.val<(i.val:ℝ)+1 at hi
  change (j.val:ℝ)<(2:ℝ)^n*x.val ∧ (2:ℝ)^n*x.val<(j.val:ℝ)+1 at hj
  rcases lt_or_gt_of_ne (fun he => h (Fin.ext he) : i.val≠j.val) with hl|hl
  · have hc : (i.val:ℝ)+1≤(j.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hl)
    linarith only [hi.2,hj.1,hc]
  · have hc : (j.val:ℝ)+1≤(i.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hl)
    linarith only [hj.2,hi.1,hc]

lemma intervalLaw_gridOpen (n : ℕ) (i : Fin (2^n)) :
    intervalLaw (gridOpen n i)=ENNReal.ofReal (radius n) := by
  let N := (2:ℝ)^n
  have hN : 0<N := by unfold N; positivity
  have hs : (Subtype.val : RealPosition → ℝ) '' gridOpen n i =
      Ioo ((i.val:ℝ)/N) (((i.val:ℝ)+1)/N) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change (i.val:ℝ)<N*y.val ∧ N*y.val<(i.val:ℝ)+1 at hy
      exact ⟨(div_lt_iff₀ hN).mpr (by simpa only [mul_comm] using hy.1),
        (lt_div_iff₀ hN).mpr (by simpa only [mul_comm] using hy.2)⟩
    · rintro ⟨hl,hu⟩
      have hN' : (i.val:ℝ)+1≤N := by
        unfold N
        norm_cast
        exact i.isLt
      have h₀ : 0≤(i.val:ℝ)/N := div_nonneg (Nat.cast_nonneg _) hN.le
      have h₁ : ((i.val:ℝ)+1)/N≤1 := (div_le_iff₀ hN).mpr (by simpa only [one_mul] using hN')
      refine ⟨⟨x,h₀.trans hl.le,hu.le.trans h₁⟩,?_,rfl⟩
      change (i.val:ℝ)<N*x ∧ N*x<(i.val:ℝ)+1
      constructor
      · have h := (div_lt_iff₀ hN).mp hl
        simpa only [mul_comm] using h
      · have h := (lt_div_iff₀ hN).mp hu
        simpa only [mul_comm] using h
  rw [intervalLaw_apply,hs,Real.volume_Ioo,← sub_div]
  have he : (i.val:ℝ)+1-(i.val:ℝ)=1 := by ring
  rw [he,radius,one_div,one_div]
  exact congrArg ENNReal.ofReal (inv_pow (2:ℝ) n).symm

def openEdge (n : ℕ) (e : Edges n) : Set (Point n) :=
  (fun x => pointAt x e.2) '' gridOpen n e.1

def openHalfEdge (n : ℕ) (f : Edges n × Bool) : Set (Point n) :=
  (fun x => pointAt x f.1.2) '' gridOpen (n+1) (refinedEdgePosition n f)

def realizeFineStar (n : ℕ) (v : Vertex (n+1)) : Set (Point (n+1)) :=
  {realizeVertex v} ∪ ⋃ e : {e : Edges (n+1) // ∃ s, fineEnd n e s=v}, openEdge (n+1) e.val

theorem openEdge_measurable (n : ℕ) (e : Edges n) : MeasurableSet (openEdge n e) :=
  (pointAt_embedding n e.2).measurableSet_image.mpr (gridOpen_measurable n e.1)

theorem openEdge_mass (n : ℕ) (e : Edges n) :
    levelLaw n (openEdge n e)=(1/2:ℝ≥0∞)^(n+n.sqrt) := by
  rw [openEdge,levelLaw_sheet_density n e.2 (gridOpen_measurable n e.1),
    intervalLaw_gridOpen,pow_add,radius,ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

theorem openHalfEdge_mass (n : ℕ) (f : Edges n × Bool) :
    levelLaw n (openHalfEdge n f)=(1/2:ℝ≥0∞)^(n+1+n.sqrt) := by
  rw [openHalfEdge,levelLaw_sheet_density n f.1.2 (gridOpen_measurable _ _),
    intervalLaw_gridOpen,pow_add,radius,ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

lemma openEdge_unique {n : ℕ} {e f : Edges n} {p : Point n}
    (he : p∈openEdge n e) (hf : p∈openEdge n f) : e=f := by
  obtain ⟨x,hx,rfl⟩ := he
  obtain ⟨y,hy,he⟩ := hf
  have hxy : y=x := congrArg baseCoordinate he
  subst y
  exact Prod.ext (gridOpen_unique hx hy)
    (pointAt_sheet_unique (gridOpen_no_gluing n e.1 hx) he).symm

lemma openEdge_fold_iff (n : ℕ) {p : Point (n+1)} {e : Edges (n+1)} (he : p∈openEdge (n+1) e)
    (f : Edges n × Bool) :
    arclengthFold n p∈openHalfEdge n f ↔ subdividedFoldEdge n e=f := by
  obtain ⟨y,hy,rfl⟩ := he
  rw [arclengthFold_pointAt]
  constructor
  · rintro ⟨x,hx,he⟩
    have hxy : x=y := congrArg baseCoordinate he
    subst x
    have hpos : refinedEdgePosition n f=e.1 := gridOpen_unique hx hy
    have hsheet : f.1.2=restrictSheet n e.2 :=
      pointAt_sheet_unique (gridOpen_no_old_gluing n e.1 hy) he
    have hpair : (f.1.1,f.2)=cutEdgeIndex n e.1 := (cutEdgeIndex n).symm.injective
      (hpos.trans ((cutEdgeIndex n).symm_apply_apply e.1).symm)
    exact Prod.ext (Prod.ext (congrArg Prod.fst hpair).symm hsheet.symm)
      (congrArg Prod.snd hpair).symm
  · rintro rfl
    refine ⟨y,?_,rfl⟩
    rwa [refinedEdgePosition_fold]

theorem measuredStar_inter_preimage (n : ℕ) (v : Vertex (n+1)) (f : Edges n × Bool) :
    arclengthFold n ⁻¹' openHalfEdge n f ∩ realizeFineStar n v =
      ⋃ e : IncidentLift n v f, openEdge (n+1) e.val := by
  ext p
  constructor
  · rintro ⟨hpre,hstar⟩
    rcases hstar with hcenter|harc
    · have hcp : p=realizeVertex v := hcenter
      subst p
      obtain ⟨x,hx,hfold⟩ := hpre
      have he : x=dyadicPoint v.val.1 := congrArg baseCoordinate hfold
      subst x
      exact (gridOpen_excludes_grid (n+1) (refinedEdgePosition n f) v.val.1 hx).elim
    · obtain ⟨e,he⟩ := mem_iUnion.mp harc
      have hfold := (openEdge_fold_iff n he f).mp hpre
      exact mem_iUnion.mpr ⟨⟨e.val,hfold,e.property⟩,he⟩
  · intro hp
    obtain ⟨e,he⟩ := mem_iUnion.mp hp
    exact ⟨(openEdge_fold_iff n he f).mpr e.property.1,
      Or.inr (mem_iUnion.mpr ⟨⟨e.val,e.property.2⟩,he⟩)⟩

noncomputable local instance liftFintype (n : ℕ) (v : Vertex (n+1)) (f : Edges n × Bool) :
    Fintype (IncidentLift n v f) := Fintype.ofFinite _

theorem measuredStar_mass (n : ℕ) (v : Vertex (n+1)) (f : Edges n × Bool) :
    levelLaw (n+1) (arclengthFold n ⁻¹' openHalfEdge n f ∩ realizeFineStar n v) =
      (Fintype.card (IncidentLift n v f):ℝ≥0∞)*(1/2)^(n+1+(n+1).sqrt) := by
  rw [measuredStar_inter_preimage,measure_iUnion,tsum_fintype]
  · simp only [openEdge_mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  · intro e g heg
    apply Set.disjoint_left.mpr
    intro p hpe hpg
    exact heg (Subtype.ext (openEdge_unique hpe hpg))
  · exact fun e => openEdge_measurable (n+1) e.val

/-- The actual Borel measures satisfy the vertex-star equation.
Its multiplicative factor is independent of the incident half-edge. -/
theorem measuredStar_ratio (n : ℕ) (v : Vertex (n+1)) (f : Edges n × Bool)
    (s : Bool) (hs : coarseEnd n f s=foldVertex n v) :
    levelLaw (n+1) (arclengthFold n ⁻¹' openHalfEdge n f ∩ realizeFineStar n v) =
      (if IsBranchStep n ∧ v.val.1.val%2≠1 then 1/2 else 1) * levelLaw n (openHalfEdge n f) := by
  rw [measuredStar_mass,incidentLift_card n v f s hs,openHalfEdge_mass]
  by_cases hb : IsBranchStep n
  · have hcount := (branchStep_iff_newBit n).mp hb
    have hexp : n+1+(n+1).sqrt=n+1+n.sqrt+1 := by omega
    rw [hexp,pow_succ (1/2:ℝ≥0∞) (n+1+n.sqrt)]
    by_cases hv : v.val.1.val%2=1
    · simp only [hb,hv,true_and,if_true,ne_eq,eq_self,not_true_eq_false,if_false,Nat.cast_ofNat,one_mul]
      rw [mul_left_comm 2,show (2:ℝ≥0∞)*(1/2)=1 by
        rw [one_div,ENNReal.mul_inv_cancel (by norm_num) (by simp)],mul_one]
    · simp [hb,hv,mul_comm]
  · have hexp : n+1+(n+1).sqrt=n+1+n.sqrt := by rw [noBranchStep_sameBits n hb]
    rw [hexp]
    simp [hb]

def closedHalfEdge (n : ℕ) (f : Edges n × Bool) : Set (Point n) :=
  (fun x => pointAt x f.1.2) '' edgeInterval (n+1) (refinedEdgePosition n f)

def halfBoundary (n : ℕ) (f : Edges n × Bool) : Set RealPosition :=
  let N := (2:ℝ)^(n+1)
  let j := ((refinedEdgePosition n f).val:ℝ)
  {x | N*x.val=j ∨ N*x.val=j+1}

lemma halfBoundary_finite (n : ℕ) (f : Edges n × Bool) : (halfBoundary n f).Finite := by
  let N := (2:ℝ)^(n+1)
  let j := ((refinedEdgePosition n f).val:ℝ)
  have hN : N≠0 := by unfold N; positivity
  have hsub (a : ℝ) : {x : RealPosition | N*x.val=a}.Subsingleton := by
    intro x hx y hy
    apply Subtype.ext
    apply mul_left_cancel₀ hN
    change N*x.val=a at hx
    change N*y.val=a at hy
    exact hx.trans hy.symm
  exact (hsub j).finite.union (hsub (j+1)).finite

lemma levelLaw_null_base_finite (n : ℕ) {B : Set RealPosition} (hB : B.Finite) :
    levelLaw n (baseCoordinate ⁻¹' B)=0 := by
  have h := congrArg (fun μ : Measure RealPosition => μ B) (levelLaw_map_baseCoordinate n)
  change (levelLaw n).map baseCoordinate B = intervalLaw B at h
  rw [Measure.map_apply (baseCoordinate_lipschitz n).continuous.measurable hB.measurableSet,
    intervalLaw_apply] at h
  exact h.trans ((hB.image Subtype.val).countable.measure_zero _)

lemma openHalfEdge_subset_closed (n : ℕ) (f : Edges n × Bool) :
    openHalfEdge n f ⊆ closedHalfEdge n f := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,⟨hx.1.le,hx.2.le⟩,rfl⟩

lemma closedHalfEdge_diff_open_subset (n : ℕ) (f : Edges n × Bool) :
    closedHalfEdge n f \ openHalfEdge n f ⊆ baseCoordinate ⁻¹' halfBoundary n f := by
  rintro p ⟨⟨x,hx,rfl⟩,hopen⟩
  by_contra! hn
  change ¬ ((2:ℝ)^(n+1)*x.val=((refinedEdgePosition n f).val:ℝ) ∨
    (2:ℝ)^(n+1)*x.val=((refinedEdgePosition n f).val:ℝ)+1) at hn
  exact hopen ⟨x,⟨lt_of_le_of_ne hx.1 (fun h => hn (Or.inl h.symm)),
    lt_of_le_of_ne hx.2 (fun h => hn (Or.inr h))⟩,rfl⟩

lemma halfEdge_mass_open_eq_closed (n : ℕ) (f : Edges n × Bool) :
    levelLaw n (openHalfEdge n f)=levelLaw n (closedHalfEdge n f) :=
  measure_eq_measure_of_null_diff (openHalfEdge_subset_closed n f)
    (measure_mono_null (closedHalfEdge_diff_open_subset n f)
      (levelLaw_null_base_finite n (halfBoundary_finite n f)))

lemma star_mass_open_eq_closed (n : ℕ) (v : Vertex (n+1)) (f : Edges n × Bool) :
    levelLaw (n+1) (arclengthFold n ⁻¹' openHalfEdge n f ∩ realizeFineStar n v)=
      levelLaw (n+1) (arclengthFold n ⁻¹' closedHalfEdge n f ∩ realizeFineStar n v) := by
  apply measure_eq_measure_of_null_diff
  · exact inter_subset_inter_left _ (preimage_mono (openHalfEdge_subset_closed n f))
  · apply measure_mono_null _ (levelLaw_null_base_finite (n+1) (halfBoundary_finite n f))
    intro p hp
    apply (show baseCoordinate (arclengthFold n p) ∈ halfBoundary n f from
      closedHalfEdge_diff_open_subset n f ⟨hp.1.1,fun h => hp.2 ⟨h,hp.1.2⟩⟩)

theorem measuredStar_closed_ratio (n : ℕ) (v : Vertex (n+1)) (f : Edges n × Bool)
    (s : Bool) (hs : coarseEnd n f s=foldVertex n v) :
    levelLaw (n+1) (arclengthFold n ⁻¹' closedHalfEdge n f ∩ realizeFineStar n v) /
      levelLaw n (closedHalfEdge n f) =
      if IsBranchStep n ∧ v.val.1.val%2≠1 then 1/2 else 1 := by
  rw [← star_mass_open_eq_closed,← halfEdge_mass_open_eq_closed,
    measuredStar_ratio n v f s hs,openHalfEdge_mass]
  exact ENNReal.mul_div_cancel_right
    (pow_ne_zero _ (by simp)) (by simp)

#print axioms measuredStar_closed_ratio

/-- The closed star used in Cheeger–Kleiner consists of the entire
edges incident to the specified vertex. -/
def closedFineStar (n : ℕ) (v : Vertex (n+1)) : Set (Point (n+1)) :=
  ⋃ e : {e : Edges (n+1) // ∃ s, fineEnd n e s=v}, edgeArc (n+1) e.val

lemma dyadic_left_mem_edgeInterval (n : ℕ) (i : Fin (2^n)) :
    dyadicPoint (⟨i.val,by omega⟩ : Position n)∈edgeInterval n i := by
  have hN : (2:ℝ)^n ≠ 0 := by positivity
  have h : (2:ℝ)^n*(dyadicPoint (⟨i.val,by omega⟩ : Position n)).val=(i.val:ℝ) := by
    change (2:ℝ)^n*((i.val:ℝ)/(2:ℝ)^n)=(i.val:ℝ)
    field_simp
  change (i.val:ℝ)≤_ ∧ _≤(i.val:ℝ)+1
  rw [h]
  constructor <;> linarith

lemma dyadic_right_mem_edgeInterval (n : ℕ) (i : Fin (2^n)) :
    dyadicPoint (⟨i.val+1,by omega⟩ : Position n)∈edgeInterval n i := by
  have hN : (2:ℝ)^n ≠ 0 := by positivity
  have h : (2:ℝ)^n*(dyadicPoint (⟨i.val+1,by omega⟩ : Position n)).val=(i.val:ℝ)+1 := by
    change (2:ℝ)^n*(((i.val+1:ℕ):ℝ)/(2:ℝ)^n)=(i.val:ℝ)+1
    push_cast
    field_simp
  change (i.val:ℝ)≤_ ∧ _≤(i.val:ℝ)+1
  rw [h]
  constructor <;> linarith

lemma realizeFineEnd_mem_arc (n : ℕ) (e : Edges (n+1)) (s : Bool) :
    realizeVertex (fineEnd n e s)∈edgeArc (n+1) e := by
  cases s
  · exact ⟨_,dyadic_left_mem_edgeInterval (n+1) e.1,
      (realizeVertex_representative _ _).symm⟩
  · exact ⟨_,dyadic_right_mem_edgeInterval (n+1) e.1,
      (realizeVertex_representative _ _).symm⟩

lemma fine_vertex_incident (n : ℕ) (v : Vertex (n+1)) :
    ∃ e : Edges (n+1), ∃ s, fineEnd n e s=v := by
  let t := v.val.1
  by_cases hlt : t.val<2^(n+1)
  · refine ⟨(⟨t.val,hlt⟩,v.val.2),false,?_⟩
    change makeVertex (⟨t.val,by have := t.isLt; omega⟩ : Position (n+1)) v.val.2=v
    exact Subtype.ext (Prod.ext (Fin.ext rfl) v.property)
  · have hpos : 0<t.val := by
      have h : 0<2^(n+1) := by positivity
      omega
    have hl : t.val-1<2^(n+1) := by have := t.isLt; omega
    refine ⟨(⟨t.val-1,hl⟩,v.val.2),true,?_⟩
    change makeVertex (⟨t.val-1+1,by omega⟩ : Position (n+1)) v.val.2=v
    have he : (⟨t.val-1+1,by omega⟩ : Position (n+1))=t := Fin.ext (by
      change t.val-1+1=t.val
      omega)
    rw [he]
    exact Subtype.ext (Prod.ext rfl v.property)

lemma realizeFineStar_subset_closed (n : ℕ) (v : Vertex (n+1)) :
    realizeFineStar n v ⊆ closedFineStar n v := by
  intro p hp
  rcases hp with hc|ha
  · have h : p=realizeVertex v := hc
    subst p
    obtain ⟨e,s,he⟩ := fine_vertex_incident n v
    exact mem_iUnion.mpr ⟨⟨e,s,he⟩,he ▸ realizeFineEnd_mem_arc n e s⟩
  · obtain ⟨e,x,hx,rfl⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨e,x,⟨hx.1.le,hx.2.le⟩,rfl⟩

def allGrid (n : ℕ) : Set RealPosition := range (dyadicPoint (n:=n))

lemma edgeArc_diff_open_subset (n : ℕ) (e : Edges n) :
    edgeArc n e \ openEdge n e ⊆ baseCoordinate ⁻¹' allGrid n := by
  rintro _ ⟨⟨x,hx,rfl⟩,hn⟩
  change x∈allGrid n
  change (e.1.val:ℝ) ≤ (2:ℝ)^n*x.val ∧ (2:ℝ)^n*x.val ≤ (e.1.val:ℝ)+1 at hx
  let a : Position n := ⟨e.1.val,by have := e.1.isLt; omega⟩
  let b : Position n := ⟨e.1.val+1,by have := e.1.isLt; omega⟩
  have hN : (2:ℝ)^n≠0 := by positivity
  by_cases hleft : (2:ℝ)^n*x.val=(e.1.val:ℝ)
  · refine ⟨a,Subtype.ext ?_⟩
    change (e.1.val:ℝ)/(2:ℝ)^n=x.val
    apply (div_eq_iff hN).mpr
    rw [mul_comm,hleft]
  · have hright : (2:ℝ)^n*x.val=(e.1.val:ℝ)+1 := by
      by_contra! hcontra
      exact hn ⟨x,⟨lt_of_le_of_ne hx.1 (Ne.symm hleft),lt_of_le_of_ne hx.2 hcontra⟩,rfl⟩
    refine ⟨b,Subtype.ext ?_⟩
    change (((e.1.val+1:ℕ):ℝ)/(2:ℝ)^n)=x.val
    push_cast
    apply (div_eq_iff hN).mpr
    rw [mul_comm,hright]

lemma closedFineStar_diff_null (n : ℕ) (v : Vertex (n+1)) :
    levelLaw (n+1) (closedFineStar n v \ realizeFineStar n v)=0 := by
  have hgrid : (allGrid (n+1)).Finite := Set.finite_range _
  apply measure_mono_null _ (levelLaw_null_base_finite (n+1) hgrid)
  rintro p ⟨hp,hn⟩
  obtain ⟨e,he⟩ := mem_iUnion.mp hp
  exact edgeArc_diff_open_subset (n+1) e.val
    ⟨he,fun hh => hn (Or.inr (mem_iUnion.mpr ⟨e,hh⟩))⟩

theorem measuredClosedStar_ratio (n : ℕ) (v : Vertex (n+1)) (f : Edges n × Bool)
    (s : Bool) (hs : coarseEnd n f s=foldVertex n v) :
    levelLaw (n+1) (arclengthFold n ⁻¹' closedHalfEdge n f ∩ closedFineStar n v) /
      levelLaw n (closedHalfEdge n f) =
      if IsBranchStep n ∧ v.val.1.val%2≠1 then 1/2 else 1 := by
  have he : levelLaw (n+1) (arclengthFold n ⁻¹' closedHalfEdge n f ∩ realizeFineStar n v)=
      levelLaw (n+1) (arclengthFold n ⁻¹' closedHalfEdge n f ∩ closedFineStar n v) := by
    apply measure_eq_measure_of_null_diff
    · exact inter_subset_inter_right _ (realizeFineStar_subset_closed n v)
    · apply measure_mono_null _ (closedFineStar_diff_null n v)
      exact fun _ hp => ⟨hp.1.2,fun hv => hp.2 ⟨hp.1.1,hv⟩⟩
  rw [← he]
  exact measuredStar_closed_ratio n v f s hs

#print axioms measuredClosedStar_ratio

#print axioms measuredStar_mass
#print axioms measuredStar_ratio

end
end SparseBranching
