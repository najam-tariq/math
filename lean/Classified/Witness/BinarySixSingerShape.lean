module

public import Witness.BinarySingerProjection
public import Witness.BinaryProjectiveAction
public import Mathlib.GroupTheory.PGroup
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.BinarySixSinger

open BinarySinger

abbrev V := Fin 6 → K
abbrev Point := BinaryRankOne.Points 6

def L : BinarySL 6 →* Module.End K V where
  toFun g := Matrix.toLin' g.val
  map_one' := Matrix.toLin'_one
  map_mul' _ _ := Matrix.toLin'_mul _ _

def fixed (g : BinarySL 6) : Submodule K V := (L g-1).ker

def core (g : BinarySL 6) : Submodule K V := (average (L g)).ker

def P (g : BinarySL 6) : Subgroup (BinarySL 6) := Subgroup.zpowers g

theorem act_as_L (g : BinarySL 6) (p : Point) : (g • p).val=L g p.val := rfl

theorem cardP (g : BinarySL 6) (hg : orderOf g=31) : Nat.card (P g) = 31 :=
  (Nat.card_zpowers g).trans hg

theorem pow_from_order (g : BinarySL 6) (hg : orderOf g=31) : (L g)^31=1 := by
  have h := pow_orderOf_eq_one g
  rw [hg] at h
  simpa only [map_pow,map_one] using congrArg L h

private theorem dimV : Module.finrank K V=6 := by
  simp [V]

local instance : Finite Point := inferInstanceAs (Finite {v : V // v≠0})

private theorem pointCard : Nat.card Point=63 := by
  change Nat.card {v : V // v≠0}=63
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem fixed_mem (g : BinarySL 6) (x : V) : x∈fixed g ↔ L g x=x :=
  sub_eq_zero

private theorem fixedPoints_iff (g : BinarySL 6) (p : Point) :
    p∈MulAction.fixedPoints (P g) Point ↔ p.val∈fixed g := by
  rw [fixed_mem]
  constructor
  · intro h
    exact congrArg (fun a : Point => a.val) (h ⟨g,Subgroup.mem_zpowers g⟩)
  · intro h a
    exact smul_eq_self_of_mem_zpowers a.property (Subtype.ext h)

/-- Nonzero points in a binary subspace number two to its dimension minus one. -/
theorem nonzero_card (W : Submodule K V) :
    Nat.card {x : W // x≠0} = 2^Module.finrank K W - 1 := by
  classical
  letI := Fintype.ofFinite W
  letI : Unique {x : W // x=0} :=
    { default := ⟨0,rfl⟩, uniq := fun x => Subtype.ext x.property }
  have hW : Fintype.card W=2^Module.finrank K W := by
    rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=K) (V:=W),Nat.card_zmod]
  have hz : Fintype.card {x : W // x=0}=1 := Fintype.card_unique
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun x : W => x=0),hW,hz]

private def fixedEquiv (g : BinarySL 6) :
    (MulAction.fixedPoints (P g) Point) ≃ {x : fixed g // x≠0} where
  toFun p := ⟨⟨p.val.val,(fixedPoints_iff g p.val).mp p.property⟩,
    fun h => p.val.property (congrArg Subtype.val h)⟩
  invFun q :=
    let x : Point := ⟨q.val.val,fun h => q.property (Subtype.ext h)⟩
    ⟨x,(fixedPoints_iff g x).mpr q.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fixed_finrank (g : BinarySL 6) (hg : orderOf g=31) :
    Module.finrank K (fixed g)=1 := by
  have hdim : Module.finrank K (fixed g) ≤ 6 := by
    exact (Submodule.finrank_le (fixed g)).trans dimV.le
  have hneq : Module.finrank K (fixed g)≠6 := by
    intro he
    have ht : fixed g=⊤ := Submodule.eq_top_of_finrank_eq (he.trans dimV.symm)
    letI := BinaryRankOne.binary_faithful 6
    have hact (p : Point) : g • p=(1:BinarySL 6) • p := by
      rw [one_smul]
      apply Subtype.ext
      have h : p.val∈fixed g := ht ▸ Submodule.mem_top
      exact (fixed_mem g _).mp h
    have h1 : g=1 := FaithfulSMul.eq_of_smul_eq_smul hact
    rw [h1,orderOf_one] at hg
    omega
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hp : IsPGroup 31 (P g) := IsPGroup.of_card (n:=1) (by rw [cardP g hg,pow_one])
  have hm := hp.card_modEq_card_fixedPoints Point
  rw [pointCard,Nat.card_congr (fixedEquiv g),nonzero_card] at hm
  have hr : (2^Module.finrank K (fixed g)-1)%31=1 := hm.symm
  have certificate (d : ℕ) (hd : d≤6) (hrd : (2^d-1)%31=1) : d=1 ∨ d=6 := by
    interval_cases d <;> norm_num at *
  exact (certificate _ hdim hr).resolve_right hneq

theorem core_finrank (g : BinarySL 6) (hg : orderOf g=31) :
    Module.finrank K (core g)=5 := by
  have h := (average (L g)).finrank_range_add_finrank_ker
  rw [average_range _ (pow_from_order g hg),show (L g-1).ker=fixed g from rfl,fixed_finrank g hg,
    dimV] at h
  exact Nat.add_left_cancel (show 1+Module.finrank K (core g)=1+5 from h)

#print axioms fixed_finrank
#print axioms core_finrank
end HS.AlmostSimple.BinarySixSinger
