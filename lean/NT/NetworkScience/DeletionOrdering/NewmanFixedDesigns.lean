import NT.NetworkScience.DeletionOrdering.WeightedFixedCoupling

open Finset Filter
open scoped BigOperators Topology Classical

namespace Newman
noncomputable section
namespace Pairing

/-- A uniform fixed-count cut on the eligible population. Sites
outside that population are kept or deleted deterministically. -/
structure FixedDesign (n : ℕ) (s : Type3→Chance) where
  Eligible : Type
  Outside : Type
  [finEligible : Fintype Eligible]
  [decEligible : DecidableEq Eligible]
  [finOutside : Fintype Outside]
  [decOutside : DecidableEq Outside]
  equiv : Eligible⊕Outside ≃ Vertex n
  outside : Outside→Bool
  kept : ℕ
  rate : Chance
  rate_inl : ∀ a, (s (equiv (Sum.inl a)).1:ℝ)=rate
  rate_inr : ∀ b, (s (equiv (Sum.inr b)).1:ℝ)=Retention.deterministicRate outside b
  atMean : (kept:ℝ)=(Fintype.card Eligible:ℝ)*(rate:ℝ)
  variance : 1 ≤ (Fintype.card Eligible:ℝ)*((rate:ℝ)*(1-(rate:ℝ)))

attribute [instance] FixedDesign.finEligible FixedDesign.decEligible FixedDesign.finOutside FixedDesign.decOutside

def FixedDesign.test {n : ℕ} {s : Type3→Chance} (D : FixedDesign n s)
    (plus : Bool) (f : SimpleGraph (Vertex n)→ℝ) : ℝ :=
  weightedFixedSiteTest plus n D.equiv D.outside D.kept f

lemma FixedDesign.test_nonneg {n : ℕ} {s : Type3→Chance} (D : FixedDesign n s)
    (plus : Bool) (f : SimpleGraph (Vertex n)→ℝ) (hf : ∀ G,0 ≤ f G) : 0 ≤ D.test plus f :=
  weightedFixedSiteTest_nonneg plus n D.equiv D.outside D.kept f hf

theorem FixedDesign.test_le {n : ℕ} {s : Type3→Chance} (D : FixedDesign n s)
    (plus : Bool) (f : SimpleGraph (Vertex n)→ℝ) (hf : ∀ G,0 ≤ f G)
    (hmono : Monotone f ∨ Antitone f) :
    D.test plus f ≤ 512*weightedSiteTest plus n s f :=
  weightedFixedSiteTest_le plus n D.equiv D.outside D.kept D.rate s D.rate.2.1 D.rate.2.2
    D.atMean D.variance D.rate_inl D.rate_inr f hf hmono

def uniformDesign (n : ℕ) (r : Chance) (k : ℕ)
    (hk : (k:ℝ)=((178000*n:ℕ):ℝ)*(1-(r:ℝ)))
    (hv : 1 ≤ ((178000*n:ℕ):ℝ)*((1-(r:ℝ))*(r:ℝ))) :
    FixedDesign n (uniform r) where
  Eligible := Vertex n
  Outside := Empty
  equiv := Equiv.sumEmpty _ _
  outside := Empty.elim
  kept := k
  rate := uniform r 0
  rate_inl _ := rfl
  rate_inr b := b.elim
  atMean := by simpa only [vertex_card,uniform] using hk
  variance := by simpa only [vertex_card,uniform,sub_sub_cancel] using hv

def typeVertexEquiv (n : ℕ) (i : Type3) :
    TypeVertices n i ≃ {v : Vertex n // v.1=i} where
  toFun v := ⟨⟨i,v⟩,rfl⟩
  invFun v := v.2 ▸ v.1.2
  left_inv _ := rfl
  right_inv v := by
    rcases v with ⟨⟨j,x⟩,h⟩
    change j=i at h
    subst j
    rfl

abbrev OtherVertices (n : ℕ) (i : Type3) := {v : Vertex n // v.1 ≠ i}

def splitTypeVertices (n : ℕ) (i : Type3) : TypeVertices n i⊕OtherVertices n i ≃ Vertex n :=
  (Equiv.sumCongr (typeVertexEquiv n i) (Equiv.refl _)).trans (Equiv.sumCompl (fun v : Vertex n => v.1=i))

@[simp] lemma splitTypeVertices_inl (n : ℕ) (i : Type3) (v : TypeVertices n i) :
    splitTypeVertices n i (Sum.inl v)=⟨i,v⟩ := rfl
@[simp] lemma splitTypeVertices_inr (n : ℕ) (i : Type3) (v : OtherVertices n i) :
    splitTypeVertices n i (Sum.inr v)=v.1 := rfl

/-- An exact targeted cut: classes strictly above the active class
are deleted, and classes strictly below it are kept. -/
def targetedDesign (n : ℕ) (s : Type3→Chance) (i : Type3) (k : ℕ)
    (hfixed : ∀ j, j ≠ i → (s j:ℝ)=if j < i then 1 else 0)
    (hk : (k:ℝ)=(vertices n i:ℝ)*(s i:ℝ))
    (hv : 1 ≤ (vertices n i:ℝ)*((s i:ℝ)*(1-(s i:ℝ)))) :
    FixedDesign n s where
  Eligible := TypeVertices n i
  Outside := OtherVertices n i
  equiv := splitTypeVertices n i
  outside := fun v => decide (v.1.1 < i)
  kept := k
  rate := s i
  rate_inl _ := rfl
  rate_inr v := by
    rw [splitTypeVertices_inr,hfixed v.1.1 v.2]
    simp [Retention.deterministicRate]
  atMean := by simpa only [TypeVertices,Fintype.card_fin] using hk
  variance := by simpa only [TypeVertices,Fintype.card_fin] using hv

/-- Exact counts for the two cuts at which the giant disappears. -/
def negativeDesign (plus : Bool) (n : ℕ) : FixedDesign (n+1) (subcriticalRetention plus) := by
  have hn : 1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
  cases plus
  · apply targetedDesign (n+1) (targeted targetMinusCut) (2:Type3) (300*(n+1))
    · intro j hj
      rw [targeted_minus_values]
      fin_cases j
      · rw [if_pos (by decide)]
        rfl
      · rw [if_pos (by decide)]
        rfl
      · exact (hj (by decide)).elim
    · norm_num [vertices,targeted_minus_values,Nat.cast_mul,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
      <;> ring
    · norm_num [vertices,targeted_minus_values,Nat.cast_mul,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
      linarith only [hn]
  · apply uniformDesign (n+1) randomPlusCut (106800*(n+1))
    · norm_num [randomPlusCut,Nat.cast_mul] <;> ring
    · norm_num [randomPlusCut,Nat.cast_mul]
      linarith only [hn]

/-- Exact counts for the two cuts at which the giant persists. -/
def positiveDesign (plus : Bool) (n : ℕ) : FixedDesign (n+1) (positiveRetention plus) := by
  have hn : 1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
  cases plus
  · apply uniformDesign (n+1) randomMinusCut (71200*(n+1))
    · norm_num [randomMinusCut,Nat.cast_mul] <;> ring
    · norm_num [randomMinusCut,Nat.cast_mul]
      linarith only [hn]
  · apply targetedDesign (n+1) (targeted targetPlusCut) (1:Type3) (49500*(n+1))
    · intro j hj
      rw [targeted_plus_values]
      fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at *
    · norm_num [vertices,targeted_plus_values,Nat.cast_mul]
      <;> ring
    · norm_num [vertices,targeted_plus_values,Nat.cast_mul]
      linarith only [hn]

#print axioms negativeDesign
#print axioms positiveDesign

end Pairing
end
end Newman
