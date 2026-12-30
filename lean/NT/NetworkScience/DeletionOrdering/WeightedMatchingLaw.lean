import NT.NetworkScience.DeletionOrdering.UniformLaw

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section

namespace Match

variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]

def incidenceTable (color : A→I) (p : Bare A) (i j : I) : ℕ :=
  (incidence color p.1 i j).card

def tableWeight (E : I→I→ℝ) (M : I→I→ℕ) : ℝ :=
  ∏ z : I×I, (Real.sqrt (E z.1 z.2))^M z.1 z.2

def stubProduct (color : A→I) (E : I→I→ℝ) (p : Bare A) : ℝ :=
  ∏ a : A, Real.sqrt (E (color a) (color (p.1 a)))

/-- Orientation counts from the incidence matrix are precisely the
exponents of the stub-wise square-root weights. -/
theorem stubProduct_eq_tableWeight (color : A→I) (E : I→I→ℝ) (p : Bare A) :
    stubProduct color E p=tableWeight E (incidenceTable color p) := by
  let key (a : A) := (color a,color (p.1 a))
  let f (z : I×I) := Real.sqrt (E z.1 z.2)
  have h := Finset.prod_fiberwise_eq_prod_filter' (Finset.univ : Finset A)
    (Finset.univ : Finset (I×I)) key f
  simp only [Finset.mem_univ,Finset.filter_true] at h
  change (∏ a : A, f (key a))=_
  rw [← h]
  apply Finset.prod_congr rfl
  intro z _
  have he : (Finset.univ.filter (fun a : A => key a=z))=incidence color p.1 z.1 z.2 := by
    ext a
    simp [key,incidence,Prod.ext_iff]
  rw [Finset.prod_const,he]
  rfl

def anchor (p : Bare A) (a : A) : Prop :=
  Fintype.equivFin A a < Fintype.equivFin A (p.1 a)

lemma anchor_pair (p : Bare A) (a : A) : anchor p (p.1 a) ↔ ¬anchor p a := by
  unfold anchor
  rw [p.2.involutive a]
  have hn : Fintype.equivFin A a ≠ Fintype.equivFin A (p.1 a) :=
    fun h => p.2.noFixed a ((Fintype.equivFin A).injective h).symm
  exact ⟨fun h h' => (lt_asymm h h'),fun h => lt_of_le_of_ne (le_of_not_gt h) hn.symm⟩

def anchorFlip (p : Bare A) : {a // anchor p a} ≃ {a // ¬anchor p a} where
  toFun a := ⟨p.1 a.1,fun h => ((anchor_pair p a.1).mp h) a.2⟩
  invFun a := ⟨p.1 a.1,((anchor_pair p a.1).mpr a.2)⟩
  left_inv a := Subtype.ext (p.2.involutive a.1)
  right_inv a := Subtype.ext (p.2.involutive a.1)

/-- Eq. (29) assigns one factor e_ij per unordered edge. The anchor
selects exactly one stub of each edge; the choice of ordering is
irrelevant to the resulting product. -/
def edgeWeight (color : A→I) (E : I→I→ℝ) (p : Bare A) : ℝ :=
  ∏ a ∈ Finset.univ.filter (anchor p), E (color a) (color (p.1 a))

theorem edgeWeight_eq_stubProduct (color : A→I) (E : I→I→ℝ)
    (hsym : ∀ i j, E i j=E j i) (hpos : ∀ i j, 0 ≤ E i j) (p : Bare A) :
    edgeWeight color E p=stubProduct color E p := by
  let f (a : A) := Real.sqrt (E (color a) (color (p.1 a)))
  have hf (a : A) : f (p.1 a)=f a := by simp only [f,p.2.involutive a,← hsym (color a)]
  have hmove : (∏ a ∈ Finset.univ.filter (fun a : A => ¬anchor p a), f a) =
      ∏ a ∈ Finset.univ.filter (anchor p), f a := by
    rw [Finset.prod_subtype (p := fun a => ¬anchor p a) _ (fun _ => by simp) f,
      Finset.prod_subtype (p := anchor p) _ (fun _ => by simp) f]
    exact (Fintype.prod_equiv (anchorFlip p) (fun a => f a.1) (fun a => f a.1)
      (fun a => (hf a.1).symm)).symm
  unfold edgeWeight stubProduct
  change _=∏ a : A, f a
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (anchor p),hmove,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  exact (Real.mul_self_sqrt (hpos _ _)).symm

theorem edgeWeight_eq_tableWeight (color : A→I) (E : I→I→ℝ)
    (hsym : ∀ i j, E i j=E j i) (hpos : ∀ i j, 0 ≤ E i j) (p : Bare A) :
    edgeWeight color E p=tableWeight E (incidenceTable color p) :=
  (edgeWeight_eq_stubProduct color E hsym hpos p).trans (stubProduct_eq_tableWeight color E p)

def conditionedTableEquiv (color : A→I) (M : I→I→ℕ) :
    {p : Bare A // incidenceTable color p=M} ≃ Full color M where
  toFun p := ⟨p.1.1,p.1.2.involutive,p.1.2.noFixed,fun i j => congrFun (congrFun p.2 i) j⟩
  invFun p := ⟨⟨p.1,p.2.involutive,p.2.noFixed⟩,funext fun i => funext fun j => p.2.counts i j⟩
  left_inv _ := rfl
  right_inv _ := rfl

def normalizedTableExpectation (color : A→I) (E : I→I→ℝ) (M : I→I→ℕ)
    (f : Full color M→ℝ) : ℝ :=
  (∑ p : {p : Bare A // incidenceTable color p=M},
      edgeWeight color E p.1*f (conditionedTableEquiv color M p)) /
    ∑ p : {p : Bare A // incidenceTable color p=M}, edgeWeight color E p.1

/-- The normalized Eq. (29) weight, conditional on exact incidence
counts, is the uniform prescribed-table configuration law. -/
theorem conditional_weighted_uniform (color : A→I) (E : I→I→ℝ)
    (hsym : ∀ i j, E i j=E j i) (hpos : ∀ i j, 0<E i j) (M : I→I→ℕ)
    [Nonempty (Full color M)] (f : Full color M→ℝ) :
    normalizedTableExpectation color E M f = FiniteAverage.mean f := by
  let T := {p : Bare A // incidenceTable color p=M}
  let e := conditionedTableEquiv color M
  haveI : Nonempty T := ⟨e.symm (Classical.choice inferInstance)⟩
  have ht : ∀ p : T, edgeWeight color E p.1=tableWeight E M := by
    intro p
    rw [edgeWeight_eq_tableWeight color E hsym (fun i j => (hpos i j).le),p.2]
  have hw : 0<tableWeight E M := by
    exact Finset.prod_pos fun z _ => pow_pos (Real.sqrt_pos.mpr (hpos _ _)) _
  unfold normalizedTableExpectation FiniteAverage.mean
  simp_rw [ht]
  rw [← Finset.mul_sum,e.sum_comp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_congr e,mul_comm (Fintype.card (Full color M):ℝ),mul_div_mul_left _ _ hw.ne']

def feasibleTables (color : A→I) : Finset (I→I→ℕ) :=
  Finset.univ.image (incidenceTable color)

/-- Exact decomposition of the weighted ensemble by mixing tables. The
total mass of a table is its weight times the number of matchings
realizing it. This statement does not estimate those cardinalities. -/
theorem eq29_table_decomposition (color : A→I) (E : I→I→ℝ)
    (hsym : ∀ i j, E i j=E j i) (hpos : ∀ i j, 0 ≤ E i j) (f : Bare A→ℝ) :
    (∑ p, edgeWeight color E p*f p) =
      ∑ M ∈ feasibleTables color, tableWeight E M*
        ∑ p ∈ Finset.univ.filter (fun p => incidenceTable color p=M), f p := by
  have hm : ∀ p : Bare A, incidenceTable color p ∈ feasibleTables color := fun p =>
    Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
  have h := Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset (Bare A))
    (feasibleTables color) (incidenceTable color) (fun p => edgeWeight color E p*f p)
  simp only [hm,Finset.filter_true] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro M _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [edgeWeight_eq_tableWeight color E hsym hpos,(Finset.mem_filter.mp hp).2]

theorem eq29_total_weight (color : A→I) (E : I→I→ℝ)
    (hsym : ∀ i j, E i j=E j i) (hpos : ∀ i j, 0 ≤ E i j) :
    (∑ p, edgeWeight color E p) =
      ∑ M ∈ feasibleTables color, tableWeight E M*(Fintype.card (Full color M):ℝ) := by
  have he := eq29_table_decomposition color E hsym hpos (fun _ => 1)
  simp only [mul_one,Finset.sum_const,nsmul_eq_mul,mul_one] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro M _
  rw [← Fintype.card_subtype,Fintype.card_congr (conditionedTableEquiv color M)]

#print axioms eq29_total_weight
#print axioms edgeWeight_eq_tableWeight
#print axioms conditional_weighted_uniform

end Match
end
end Newman
