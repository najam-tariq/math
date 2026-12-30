import NT.NetworkScience.DeletionOrdering.IncidenceConnections

open Finset
open scoped BigOperators Classical Nat

namespace Newman
noncomputable section
namespace Match

/-- Build a one-type matching on any label set of even cardinality. -/
def bareOfEven {X : Type*} [Fintype X] {m : ℕ} (h : Fintype.card X=2*m) : Bare X := by
  let e : Bool×Fin m ≃ X := Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,h])
  let f : Equiv.Perm (Bool×Fin m) :=
    ⟨PairBlocks.flip,PairBlocks.flip,by rintro ⟨b,x⟩; cases b <;> rfl,
      by rintro ⟨b,x⟩; cases b <;> rfl⟩
  have hi : Function.Involutive f := fun a => f.left_inv a
  have hn : ∀ a, f a≠a := by
    rintro ⟨b,x⟩ hh
    have he := congrArg Prod.fst hh
    change (!b)=b at he
    cases b <;> contradiction
  let p : Equiv.Perm X := (e.symm.trans f).trans e
  refine ⟨p,⟨?_,?_⟩⟩
  · intro a
    simp only [p,Equiv.trans_apply,Equiv.symm_apply_apply]
    rw [hi (e.symm a),Equiv.apply_symm_apply]
  · intro a h'
    apply hn (e.symm a)
    simpa only [p,Equiv.trans_apply,Equiv.symm_apply_apply] using congrArg e.symm h'

variable {A I : Type*} [Fintype A] [Fintype I] [LinearOrder I] (color : A→I) (M : I→I→ℕ)

def diagFactor : ℕ := ∏ i,(M i i)!

def offFactor : ℕ := ∏ z : Upper I,(M z.1.1 z.1.2)!

def diagNorm : ℕ := ∏ i,2^(M i i/2)*(M i i/2)!

lemma diag_count (r : Route color M) (he : ∀ i, M i i%2=0) (i : I) :
    Fintype.card (Bare (Cell color M r i i))*(2^(M i i/2)*(M i i/2)!)=(M i i)! := by
  have hm : M i i=2*(M i i/2) := by have hh := he i; omega
  have hcard : Fintype.card (Cell color M r i i)=2*(M i i/2) :=
    (cell_card color M r i i).trans hm
  have h := bare_count_mul_even (bareOfEven hcard) hcard
  rw [← hm] at h
  exact h

lemma off_count (r : Route color M) (hs : ∀ i j,M i j=M j i) (z : Upper I) :
    Fintype.card (Cell color M r z.1.1 z.1.2 ≃ Cell color M r z.1.2 z.1.1)=(M z.1.1 z.1.2)! := by
  have h : Fintype.card (Cell color M r z.1.1 z.1.2)=Fintype.card (Cell color M r z.1.2 z.1.1) := by
    simp only [cell_card]
    exact hs _ _
  rw [Fintype.card_equiv (Fintype.equivOfCardEq h),cell_card]

lemma connection_count_mul (r : Route color M)
    (hs : ∀ i j,M i j=M j i) (he : ∀ i,M i i%2=0) :
    Fintype.card (GivenRoute r)*diagNorm M=diagFactor M*offFactor M := by
  rw [Fintype.card_congr GivenRoute.equivConnections,Fintype.card_prod,Fintype.card_pi,Fintype.card_pi]
  -- Pull the product of diagonal normalizations alongside their fibers.
  rw [show (∏ z : Upper I,Fintype.card (Cell color M r z.1.1 z.1.2 ≃ Cell color M r z.1.2 z.1.1)) =
    offFactor M by unfold offFactor; exact Finset.prod_congr rfl (fun z _ => off_count color M r hs z)]
  rw [mul_right_comm,diagNorm,← Finset.prod_mul_distrib]
  unfold diagFactor
  congr 1
  exact Finset.prod_congr rfl (fun i _ => diag_count color M r he i)

/-- Each allocation has a fiber whose matching count is determined
only by the table. This is an exact identity with no asymptotic
rounding. -/
theorem table_card_times_diagNorm
    (hs : ∀ i j,M i j=M j i) (he : ∀ i,M i i%2=0) :
    Fintype.card (Full color M)*diagNorm M =
      Fintype.card (Route color M)*(diagFactor M*offFactor M) := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (routeOfFull color M))
  rw [Fintype.card_sigma] at h
  rw [← h,Finset.sum_mul]
  have hh (r : Route color M) :
      Fintype.card {p // routeOfFull color M p=r}*diagNorm M=diagFactor M*offFactor M :=
    connection_count_mul color M r hs he
  simp only [hh,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul]

abbrev Lower (I : Type*) [LT I] := {z : I×I // z.2<z.1}

def upperLowerEquiv : Upper I ≃ Lower I where
  toFun z := ⟨z.1.swap,z.2⟩
  invFun z := ⟨z.1.swap,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma directedFactor_split (hs : ∀ i j,M i j=M j i) :
    (∏ i,∏ j,(M i j)!)=diagFactor M*offFactor M*offFactor M := by
  classical
  let f (z : I×I) := (M z.1 z.2)!
  let U := (Finset.univ : Finset (I×I)).filter (fun z => z.1<z.2)
  let L := (Finset.univ : Finset (I×I)).filter (fun z => z.2<z.1)
  let D := (Finset.univ : Finset (I×I)).filter (fun z => z.1=z.2)
  have hDL : Disjoint D L := by
    apply Finset.disjoint_left.mpr
    intro z hd hl
    exact (Finset.mem_filter.mp hl).2.ne (Finset.mem_filter.mp hd).2.symm
  have hDU : Disjoint D U := by
    apply Finset.disjoint_left.mpr
    intro z hd hu
    exact (Finset.mem_filter.mp hu).2.ne (Finset.mem_filter.mp hd).2
  have hUL : Disjoint U L := by
    apply Finset.disjoint_left.mpr
    intro z hu hl
    exact lt_asymm (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hl).2
  have huni : D∪U∪L=Finset.univ := by
    ext z
    have hh := lt_trichotomy z.1 z.2
    simp only [D,U,L,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    rcases hh with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have hd : (∏ z∈D, f z)=diagFactor M := by
    let e : {z : I×I // z.1=z.2} ≃ I :=
      ⟨fun z => z.1.1,fun i => ⟨(i,i),rfl⟩,fun z =>
        Subtype.ext (Prod.ext rfl z.2),fun _ => rfl⟩
    rw [Finset.prod_subtype (p := fun z : I×I => z.1=z.2) D (fun _ => by simp [D]) f]
    exact Fintype.prod_equiv e _ _ (fun z => by
      change (M z.1.1 z.1.2)! = (M z.1.1 z.1.1)!
      rw [z.2])
  have hu : (∏ z∈U, f z)=offFactor M := by
    unfold offFactor
    exact Finset.prod_subtype (p := fun z : I×I => z.1<z.2) U (by simp [U]) f
  have hl : (∏ z∈L, f z)=offFactor M := by
    rw [Finset.prod_subtype (p := fun z : I×I => z.2<z.1) L (by simp [L]) f]
    unfold offFactor
    exact (Fintype.prod_equiv (upperLowerEquiv (I := I)) _ _
      (fun z => congrArg Nat.factorial (hs z.1.1 z.1.2))).symm
  rw [← Fintype.prod_prod_type' (fun i j => (M i j)!)]
  change (∏ z : I×I,f z)=_
  rw [← huni,Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hDL,hUL⟩),
    Finset.prod_union hDU,hd,hu,hl]

/-- Exact number of full labeled stub matchings with a specified
symmetric incidence table of even diagonal. Multiplying by the
cross-cell factorials and diagonal 2^m m! factors gives the product
of the original row factorials. -/
theorem prescribed_table_cardinality
    (hrow : ∀ i,Fintype.card (Row color i)=∑ j,M i j)
    (hs : ∀ i j,M i j=M j i) (he : ∀ i,M i i%2=0) :
    Fintype.card (Full color M)*(diagNorm M*offFactor M) =
      ∏ i,(Fintype.card (Row color i))! := by
  rw [← route_count_mul color M hrow,directedFactor_split M hs]
  calc
    _ = (Fintype.card (Full color M)*diagNorm M)*offFactor M := by ring
    _ = _ := by rw [table_card_times_diagNorm color M hs he]; ring

/-- Feasible incidence tables necessarily have the row sums, symmetry
and even diagonals required by the counting formula. -/
theorem feasible_table_constraints (p : Full color M) :
    (∀ i,Fintype.card (Row color i)=∑ j,M i j) ∧
    (∀ i j,M i j=M j i) ∧ (∀ i,M i i%2=0) := by
  let r := routeOfFull color M p
  let q : GivenRoute r := ⟨p,rfl⟩
  constructor
  · intro i
    have h := (Fintype.card_congr (Equiv.sigmaFiberEquiv ((r i).1))).symm
    rw [Fintype.card_sigma] at h
    simpa only [(r i).2,Fintype.card_fin] using h
  constructor
  · intro i j
    have h := Fintype.card_congr (GivenRoute.cellPerm q i j)
    simpa only [cell_card] using h
  · intro i
    have h := card_twice_anchors ((GivenRoute.ofMatching q).1 i)
    rw [cell_card] at h
    omega

theorem realized_table_cardinality (p : Full color M) :
    Fintype.card (Full color M)*(diagNorm M*offFactor M)=
      ∏ i,(Fintype.card (Row color i))! := by
  obtain ⟨hrow,hs,he⟩ := feasible_table_constraints color M p
  exact prescribed_table_cardinality color M hrow hs he

#print axioms realized_table_cardinality
#print axioms prescribed_table_cardinality

end Match
end
end Newman
