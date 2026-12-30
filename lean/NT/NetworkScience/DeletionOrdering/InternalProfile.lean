import NT.NetworkScience.DeletionOrdering.SupercriticalCriterion
import NT.NetworkScience.DeletionOrdering.RetentionConcentration
import NT.NetworkScience.DeletionOrdering.SiteConfigurationGiant

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section
namespace Pairing

open Match

variable {n : ℕ} {M : Counts}

abbrev InternalSet (p : Full (stubColor (n := n)) M) (i : Type3) := ↥(internal p i)

def internalOwner (S : Finset (Stub n)) (a : ↥S) : Vertex n := owner a.1

def conditionedSelf (p : Full (stubColor (n := n)) M) (i : Type3) :
    GivenInternal (stubColor (n := n)) M i (internal p i) := ⟨p,rfl⟩

lemma rowLabel_mem_internal (p : Full (stubColor (n := n)) M) (i : Type3)
    (a : Row (stubColor (n := n)) i) :
    a ∈ rowInternal p i ↔ a.1 ∈ internal p i := by
  rw [mem_rowInternal,mem_internal]
  simp only [a.2,true_and]

lemma internal_owner_degree (p : Full (stubColor (n := n)) M) (i : Type3)
    (v : TypeVertices n i) :
    OneType.degree (internalOwner (internal p i)) (rowVertex i n v) = internalDegree p v := by
  let L := Fin (degree i)
  let T : Finset L := Finset.univ.filter (fun a => SubsetSample.readMask (vertexLabels v)
    (rowInternal p i) a)
  let S := internal p i
  let U := OneType.ownerStubs (internalOwner S) (rowVertex i n v)
  let f (a : ↥T) : ↥U := by
    have h : vertexLabels v a.1 ∈ rowInternal p i := by
      have he : SubsetSample.readMask (vertexLabels v) (rowInternal p i) a.1 :=
        (Finset.mem_filter.mp a.2).2
      simpa [SubsetSample.readMask] using he
    let b : ↥S := ⟨(vertexLabels v a.1).1,(rowLabel_mem_internal p i _).mp h⟩
    exact ⟨b,(OneType.in_ownerStubs _ _ _).mpr rfl⟩
  have h₁ : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Fin.ext
    exact congrArg (fun w : ↥U => w.1.1.2.2.val) hab
  have h₂ : Function.Surjective f := by
    intro a
    rcases a with ⟨⟨⟨j,w,b⟩,hs⟩,ha⟩
    have he : (⟨j,w⟩:Vertex n)=⟨i,v⟩ :=
      (OneType.in_ownerStubs (internalOwner S) ⟨⟨j,w,b⟩,hs⟩ (rowVertex i n v)).mp ha
    have hj : j=i := congrArg Sigma.fst he
    subst j
    have hw : w=v := Fin.ext (congrArg (fun x : Vertex n => x.2.val) he)
    subst w
    have hh : (vertexLabels v b) ∈ rowInternal p i :=
      (rowLabel_mem_internal p i _).mpr hs
    have hb : b ∈ T := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by simpa [SubsetSample.readMask] using hh⟩
    exact ⟨⟨b,hb⟩,rfl⟩
  have he := Fintype.card_congr (Equiv.ofBijective f ⟨h₁,h₂⟩)
  rw [Fintype.card_coe,Fintype.card_coe] at he
  exact he.symm

lemma internal_outside_degree (p : Full (stubColor (n := n)) M) (i : Type3)
    (v : Vertex n) (hv : v.1 ≠ i) : OneType.degree (internalOwner (internal p i)) v=0 := by
  unfold OneType.degree
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hi := ((mem_internal p i a.1).mp a.2).1
  have he := (OneType.in_ownerStubs _ _ _).mp ha
  exact hv ((congrArg Sigma.fst he).symm.trans hi)

lemma internalDegree_le (p : Full (stubColor (n := n)) M) (i : Type3)
    (v : TypeVertices n i) : internalDegree p v ≤ degree i := by
  unfold internalDegree
  exact (SubsetSample.yesCount_le _).trans_eq (Fintype.card_fin _)

lemma internal_degree_cap (p : Full (stubColor (n := n)) M) (i : Type3) (v : Vertex n) :
    OneType.degree (internalOwner (internal p i)) v ≤ 5 := by
  rcases v with ⟨j,v⟩
  by_cases h : j=i
  · subst j
    change OneType.degree (internalOwner (internal p i)) (rowVertex i n v) ≤ 5
    rw [internal_owner_degree]
    exact (internalDegree_le p i v).trans (degree_bound i)
  · rw [internal_outside_degree p i _ h]
    omega

def positiveRetention (plus : Bool) : Type3→Chance :=
  if plus then targeted targetPlusCut else uniform randomMinusCut

lemma positiveRetention_at (plus : Bool) :
    positiveRetention plus (superType plus)=superRetention plus := by
  cases plus <;> rfl

lemma criticalScore_eq_mean_vertex (plus : Bool) (n : ℕ)
    (p : Full (stubColor (n := n)) M) :
    empiricalScore plus n p =
      FiniteAverage.mean (fun v : TypeVertices n (superType plus) =>
        scoreTerm (superRetention plus) (internalDegree p v)) := by
  let i := superType plus
  let J := Finset.range (degree i+1)
  change ∑ k ∈ J, scoreTerm (superRetention plus) k*
    FiniteAverage.mean (fun v : TypeVertices n i => degreeIndicator k p v) = _
  simp_rw [← FiniteAverage.mean_const_mul]
  rw [show (∑ k ∈ J, FiniteAverage.mean (fun v : TypeVertices n i =>
      scoreTerm (superRetention plus) k*degreeIndicator k p v)) =
    FiniteAverage.mean (fun v : TypeVertices n i => ∑ k ∈ J,
      scoreTerm (superRetention plus) k*degreeIndicator k p v) by
    unfold FiniteAverage.mean
    rw [← Finset.sum_div,Finset.sum_comm]]
  apply congrArg FiniteAverage.mean
  funext v
  have hr : internalDegree p v ∈ J := Finset.mem_range.mpr (Nat.lt_succ_of_le (internalDegree_le p i v))
  simp only [degreeIndicator,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq,if_pos hr]

/-- The exploded score's conditional expectation, in the actual
single-class stub population, is the empirical score times the class
population. All outside vertex degrees are zero in this submodel. -/
theorem internal_expected_explosion (plus : Bool) (n : ℕ)
    (p : Full (stubColor (n := n)) M) :
    OneType.expectedExplodedExcess
        (internalOwner (internal p (superType plus))) (fun v => positiveRetention plus v.1) =
      (vertices n (superType plus):ℝ)*empiricalScore plus n p := by
  let i := superType plus
  let S := internal p i
  let d (v : Vertex n) := OneType.degree (internalOwner S) v
  let s (v : Vertex n) := (positiveRetention plus v.1:ℝ)
  change (∑ v : Vertex n, (s v*(d v:ℝ)*((d v:ℝ)-1)-(d v:ℝ))) =
    (vertices n i:ℝ)*empiricalScore plus n p
  rw [criticalScore_eq_mean_vertex,FiniteAverage.mean]
  have he : (vertices n i:ℝ)*((∑ v : TypeVertices n i,
      scoreTerm (superRetention plus) (internalDegree p v))/Fintype.card (TypeVertices n i)) =
      ∑ v : TypeVertices n i, scoreTerm (superRetention plus) (internalDegree p v) := by
    rw [show Fintype.card (TypeVertices n i)=vertices n i from Fintype.card_fin _]
    by_cases hz : vertices n i=0
    · have hcard : Fintype.card (TypeVertices n i)=0 := (Fintype.card_fin _).trans hz
      letI : IsEmpty (TypeVertices n i) := Fintype.card_eq_zero_iff.mp hcard
      simp [hz]
    · have hh : (vertices n i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz
      field_simp
  rw [he,Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro v _
    have hd : d ⟨i,v⟩=internalDegree p v := internal_owner_degree p i v
    have hr : s ⟨i,v⟩=superRetention plus := congrArg Subtype.val (positiveRetention_at plus)
    rw [hd,hr,scoreTerm]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro v _
    have hd : d ⟨j,v⟩=0 := internal_outside_degree p i _ hj
    simp [hd]
  · simp

#print axioms internal_owner_degree
#print axioms internal_expected_explosion

end Pairing
end
end Newman
