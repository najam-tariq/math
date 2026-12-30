module

public import Witness.BinaryRankOneGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.Block

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise
namespace HS.AlmostSimple.BinaryGeometry

open BinaryRankOne
variable {n : ℕ}

private def upperMonoid (n : ℕ) : Submonoid (BinarySL n) where
  carrier := {g | g.val.BlockTriangular id}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' ha hb := Matrix.BlockTriangular.mul ha hb

/-- The upper triangular subgroup. Its diagonal is one because the field is binary. -/
def upper (n : ℕ) : Subgroup (BinarySL n) :=
  { upperMonoid n with
    inv_mem' := fun {g} hg => show g⁻¹ ∈ upperMonoid n by
      rw [← one_mul g⁻¹, ← pow_one g, ← pow_orderOf_eq_one g, ← pow_sub g (orderOf_pos g)]
      exact (upperMonoid n).pow_mem hg _ }

theorem upper_mem (g : BinarySL n) :
    g ∈ upper n ↔ g.val.BlockTriangular id := Iff.rfl

theorem upper_diagonal (g : upper n) (i : Fin n) : g.val.val i i = 1 := by
  have htri : g.val.val.BlockTriangular id := g.property
  have hp : ∏ j, g.val.val j j = 1 :=
    (Matrix.det_of_upperTriangular htri).symm.trans g.val.prop
  have hne : g.val.val i i ≠ 0 := by
    intro h
    exact one_ne_zero (hp.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) h))
  exact (by decide : ∀ t : K, t ≠ 0 → t = 1) _ hne

private abbrev UpperPosition (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private def upperEntries (f : UpperPosition n → K) : Mat n :=
  fun i j => if h : i<j then f ⟨(i,j),h⟩ else if i=j then 1 else 0

private theorem upperEntries_tri (f : UpperPosition n → K) : (upperEntries f).BlockTriangular id := by
  intro i j h
  change j < i at h
  simp [upperEntries,not_lt_of_gt h,ne_of_gt h]

private theorem upperEntries_det (f : UpperPosition n → K) : (upperEntries f).det = 1 := by
  rw [Matrix.det_of_upperTriangular (upperEntries_tri f)]
  simp [upperEntries]

private def upperEquiv (n : ℕ) : upper n ≃ (UpperPosition n → K) where
  toFun g p := g.val.val p.val.1 p.val.2
  invFun f := ⟨⟨upperEntries f,upperEntries_det f⟩,upperEntries_tri f⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · simp [upperEntries,h]
    · subst j
      simpa [upperEntries] using (upper_diagonal g i).symm
    · have ht : g.val.val.BlockTriangular id := g.property
      simp [upperEntries,not_lt_of_gt h,ne_of_gt h,ht h]
  right_inv f := by
    funext p
    simp [upperEntries,p.property]


private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem upper_two_group (n : ℕ) : IsPGroup 2 (upper n) := by
  apply IsPGroup.iff_card.mpr
  refine ⟨Nat.card (UpperPosition n),?_⟩
  rw [Nat.card_congr (upperEquiv n),Nat.card_fun,
    show Nat.card K=2 by rw [Nat.card_eq_fintype_card,ZMod.card]]

def lo (hn : 3≤n) : Fin n := ⟨0,by omega⟩
def hi (hn : 3≤n) : Fin n := ⟨n-1,by omega⟩

theorem ends (hn : 3≤n) : lo hn<hi hn := by
  change 0<n-1
  omega

def gen (i j : Fin n) (h : i≠j) := binaryTransvection ⟨i,j,h,1⟩

theorem gen_val (i j : Fin n) (h : i≠j) :
    (gen i j h).val=1+single i j 1 := rfl

theorem gen_ne_one (i j : Fin n) (h : i≠j) : gen i j h≠1 := by
  intro he
  have hh := congrArg (fun x : BinarySL n => x.val i j) he
  change (gen i j h).val i j=(1:Mat n) i j at hh
  simp [gen_val,h] at hh

theorem gen_upper (i j : Fin n) (h : i<j) : gen i j h.ne∈upper n :=
  Matrix.blockTriangular_transvection (b:=id) h.le 1

def corner (hn : 3≤n) := gen (lo hn) (hi hn) (ends hn).ne

private theorem central_single (g : BinarySL n)
    (hc : ∀ u∈upper n, u*g=g*u) (i j : Fin n) (h : i<j) :
    single i j 1*g.val=g.val*single i j 1 := by
  have he := congrArg Subtype.val (hc _ (gen_upper i j h))
  change (1+single i j 1)*g.val=g.val*(1+single i j 1) at he
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one] at he
  exact add_left_cancel he

private theorem off_corner (hn : 3≤n) (g : BinarySL n) (hc : ∀ u∈upper n, u*g=g*u)
    (i j : Fin n) (hne : i≠j) (hex : i≠lo hn ∨ j≠hi hn) : g.val i j=0 := by
  rcases hex with h|h
  · have hlt : lo hn< i := lt_of_le_of_ne (show 0≤ i.val from Nat.zero_le _) h.symm
    have hh := congrArg (fun M : Mat n => M (lo hn) j) (central_single g hc _ _ hlt)
    try dsimp only at hh
    rw [Matrix.single_mul_apply_same,Matrix.mul_single_apply_of_ne (hbj:=hne.symm),one_mul] at hh
    exact hh
  · have hlt : j<hi hn := lt_of_le_of_ne (show j.val≤n-1 by omega) h
    have hh := congrArg (fun M : Mat n => M i (hi hn)) (central_single g hc _ _ hlt)
    try dsimp only at hh
    rw [Matrix.single_mul_apply_of_ne (h:=hne),Matrix.mul_single_apply_same,mul_one] at hh
    exact hh.symm

/-- Centralizing the upper triangular subgroup forces the corner
entry to be the only possible off-diagonal entry. -/
theorem central_cases (hn : 3≤n) (g : BinarySL n) (hc : ∀ u∈upper n, u*g=g*u) :
    g=1 ∨ g=corner hn := by
  have tri : g∈upper n := by
    intro i j h
    change j< i at h
    exact off_corner hn g hc i j h.ne' (.inl (by
      intro he
      subst i
      exact (Nat.not_lt_zero j.val) h))
  have form : g.val=1+single (lo hn) (hi hn) (g.val (lo hn) (hi hn)) := by
    ext i j
    by_cases he : i=j
    · subst j
      have hh : g.val i i=1 := upper_diagonal ⟨g,tri⟩ i
      rw [hh,Matrix.add_apply,Matrix.one_apply_eq]
      by_cases hl : i=lo hn
      · subst i
        simp [Matrix.single, (ends hn).ne']
      · simp [Matrix.single,Ne.symm hl]
    by_cases hl : i=lo hn
    · subst i
      by_cases hj : j=hi hn
      · subst j; simp [he]
      · simp [Matrix.single,off_corner hn g hc _ _ he (Or.inr hj),he,Ne.symm hj]
    · simp [Matrix.single,off_corner hn g hc _ _ he (Or.inl hl),he,Ne.symm hl]
  rcases (by decide : ∀ x : K, x=0 ∨ x=1) (g.val (lo hn) (hi hn)) with h|h
  · exact Or.inl (Subtype.ext (by simpa [h] using form))
  · exact Or.inr (Subtype.ext (by rw [form,h]; rfl))

#print axioms upper_two_group
#print axioms central_cases

end HS.AlmostSimple.BinaryGeometry
