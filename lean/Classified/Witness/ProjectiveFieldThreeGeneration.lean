module

public import Witness.ProjectiveFieldRankOne
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement

namespace HS.AlmostSimple.FieldRankOne

variable {K : Type*} [Field K] {n : ℕ}

abbrev Three (K : Type*) [Field K] := SL(3,K)

def elementary (i j : Fin n) (h : i≠j) (a : K) : SL(n,K) :=
  element (Pi.single i 1) (Pi.single j a) (by rw [dotProduct_single_one]; simp [h])

theorem elementary_raw (i j : Fin n) (h : i≠j) (a : K) :
    (elementary i j h a).val=Matrix.transvection i j a :=
  element_basis i j h a

/-- Four row additions scale rows i,j by reciprocal factors. -/
private def scalePair (i j : Fin n) (h : i≠j) (a : K) : SL(n,K) :=
  elementary i j h (a-1) * elementary j i h.symm 1 *
    elementary i j h (a⁻¹-1) * elementary j i h.symm (-a)

private theorem scalePair_apply (i j : Fin n) (h : i≠j) (a : K) (ha : a≠0)
    (M : Mat K n) (r c : Fin n) :
    ((scalePair i j h a).val * M) r c =
      (if r=i then a else if r=j then a⁻¹ else 1)*M r c := by
  unfold scalePair
  simp only [SpecialLinearGroup.coe_mul, elementary_raw,Matrix.mul_assoc]
  by_cases hr : r=i
  · subst r
    simp [h,h.symm]
    field_simp
    ring
  by_cases hr' : r=j
  · subst r
    simp [h,h.symm]
    field_simp
    ring
  simp [hr,hr']

private theorem diagonal_mem (N : Subgroup (SL(n,K)))
    (h : ∀ (i j : Fin n) (hij : i≠j) (a : K), elementary i j hij a∈N)
    (j : Fin n) (s : Finset (Fin n)) (hj : j∉s)
    (d : V K n) (hd : ∀ r, r≠j → r∉s → d r=1)
    (g : SL(n,K)) (hg : g.val=diagonal d) : g∈N := by
  induction s using Finset.induction_on generalizing g d with
  | empty =>
    have hdet := g.prop
    rw [hg,det_diagonal,Finset.prod_eq_single_of_mem j (Finset.mem_univ _)
      (fun r _ hr => hd r hr (by simp))] at hdet
    have he : d=1 := by
      funext r
      by_cases hr : r=j
      · subst r; exact hdet
      · exact hd r hr (by simp)
    have hone : g=1 := by
      apply Subtype.ext
      rw [hg,he]
      exact Matrix.diagonal_one
    rw [hone]
    exact N.one_mem
  | @insert i s hi ih =>
    have hij : i≠j := fun he => hj (he ▸ Finset.mem_insert_self i s)
    have hn : d i≠0 := by
      intro hz
      have ht := g.prop
      rw [hg,det_diagonal,Finset.prod_eq_zero (Finset.mem_univ i) hz] at ht
      exact zero_ne_one ht
    let u := scalePair i j hij (d i)⁻¹
    have hu : u∈N :=
      N.mul_mem (N.mul_mem (N.mul_mem (h _ _ _ _) (h _ _ _ _)) (h _ _ _ _)) (h _ _ _ _)
    let d' : V K n := fun r => (if r=i then (d i)⁻¹ else if r=j then d i else 1)*d r
    have hnew : (u*g).val=diagonal d' := by
      change u.val*g.val=_
      ext r c
      rw [hg,scalePair_apply _ _ _ _ (inv_ne_zero hn),inv_inv]
      by_cases hr : r=c <;> simp [d',hr]
    have hred (r) (hr : r≠j) (hs : r∉s) : d' r=1 := by
      by_cases he : r=i
      · subst r; simp [d',hn]
      · simp [d',he,hr,hd r hr (by simp [he,hs])]
    exact (N.mul_mem_cancel_left hu).mp
      (ih (fun h' => hj (Finset.mem_insert_of_mem h')) d' hred (u*g) hnew)

theorem eq_top_of_elementary [NeZero n] (N : Subgroup (SL(n,K)))
    (h : ∀ (i j : Fin n) (hij : i≠j) (a : K), elementary i j hij a∈N) : N=⊤ := by
  apply top_unique
  intro g _
  let P (m : Mat K n) := ∃ u : SL(n,K), u∈N ∧ u.val=m
  have he : P g.val := by
    apply Matrix.diagonal_transvection_induction P g.val
    · intro d dEq
      let u : SL(n,K) := ⟨diagonal d,dEq.trans g.prop⟩
      refine ⟨u,diagonal_mem N h 0 (Finset.univ.erase 0) (by simp) d ?_ u rfl,rfl⟩
      intro r hr hs
      simp [hr] at hs
    · intro t
      exact ⟨elementary t.i t.j t.hij t.c,h _ _ _ _,elementary_raw t.i t.j t.hij t.c⟩
    · rintro A B ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a*b,N.mul_mem ha hb,rfl⟩
  obtain ⟨u,hu,huG⟩ := he
  exact (Subtype.ext huG : u=g) ▸ hu

theorem eq_top_of_elementary_three (N : Subgroup (Three K))
    (h : ∀ (i j : Fin 3) (hij : i≠j) (a : K), elementary i j hij a∈N) : N=⊤ :=
  eq_top_of_elementary N h

#print axioms eq_top_of_elementary
#print axioms eq_top_of_elementary_three
end HS.AlmostSimple.FieldRankOne
