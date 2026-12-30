module

public import Witness.NineSubgroupData
public import Witness.SimpleCosetIndex

@[expose] public section

open Matrix Equiv
open scoped MatrixGroups Pointwise
namespace HS.AlmostSimple
namespace NineSubgroup

local notation "G₉" => PSL(2,FieldNine)

variable (t : FieldNine) (ht : t^2=-1)

/-- The default makes the interpreter total on codes; all entries used in
the group proof carry checked determinant-one witnesses. -/
noncomputable def interpret (m : NineMatrix) : G₉ :=
  if h : m.Valid then m.psl t ht h else 1

theorem interpret_valid {m : NineMatrix} (h : m.Valid) :
    interpret t ht m = m.psl t ht h := dif_pos h

theorem interpret_mul {m n : NineMatrix} (hm : m.Valid) (hn : n.Valid) :
    interpret t ht (m.mul n) = interpret t ht m * interpret t ht n := by
  simp only [interpret_valid t ht hm,interpret_valid t ht hn,
    interpret_valid t ht (NineMatrix.valid_mul t ht hm hn)]
  exact NineMatrix.psl_mul t ht hm hn

theorem interpret_eq_iff {m n : NineMatrix} (hm : m.Valid) (hn : n.Valid) :
    interpret t ht m = interpret t ht n ↔ m.Same n := by
  simpa only [interpret_valid t ht hm, interpret_valid t ht hn] using
    NineMatrix.psl_eq_iff t ht hm hn

@[simp] theorem interpret_one : interpret t ht NineMatrix.one = 1 := by
  rw [interpret_valid t ht NineMatrix.valid_one, NineMatrix.psl_one]

theorem genA_valid : genA.Valid := by decide +kernel
theorem genB_valid : genB.Valid := by decide +kernel

include t ht in
theorem wordMatrix_valid (w : List Char) : (wordMatrix w).Valid := by
  induction w with
  | nil => exact NineMatrix.valid_one
  | cons c cs ih =>
    rw [wordMatrix]
    apply NineMatrix.valid_mul t ht _ ih
    split
    · exact genA_valid
    · exact genB_valid

/-- The candidate set of projective classes, expressed in the actual
Mathlib quotient rather than in the computational code. -/
def representedSet : Set G₉ := {g | ∃ e∈table, interpret t ht e.matrix = g}

theorem table_mem (e : Entry) (he : e ∈ table) : interpret t ht e.matrix ∈ representedSet t ht :=
  ⟨e,he,rfl⟩

theorem representedSet_one : 1 ∈ representedSet t ht := by
  let e := table[0]'(by decide)
  have he : e ∈ table := List.getElem_mem _
  have h : e.matrix = NineMatrix.one := by decide +kernel
  exact ⟨e,he,by rw [h,interpret_one]⟩

theorem representedSet_rightA {x : G₉} (hx : x ∈ representedSet t ht) :
    x * interpret t ht genA ∈ representedSet t ht := by
  obtain ⟨e,he,rfl⟩ := hx
  obtain ⟨r,hr,hs⟩ := (Option.any_eq_true _ _).mp (table_checked e he).2.2.1
  have hR : r ∈ table := List.mem_of_getElem? hr
  have ha := (table_checked e he).1
  have hb := (table_checked r hR).1
  refine ⟨r,hR,?_⟩
  exact ((interpret_eq_iff t ht (NineMatrix.valid_mul t ht ha genA_valid) hb).mpr
    (of_decide_eq_true hs)).symm.trans (interpret_mul t ht ha genA_valid)

theorem representedSet_rightB {x : G₉} (hx : x ∈ representedSet t ht) :
    x * interpret t ht genB ∈ representedSet t ht := by
  obtain ⟨e,he,rfl⟩ := hx
  obtain ⟨r,hr,hs⟩ := (Option.any_eq_true _ _).mp (table_checked e he).2.2.2
  have hR : r ∈ table := List.mem_of_getElem? hr
  have ha := (table_checked e he).1
  have hb := (table_checked r hR).1
  refine ⟨r,hR,?_⟩
  exact ((interpret_eq_iff t ht (NineMatrix.valid_mul t ht ha genB_valid) hb).mpr
    (of_decide_eq_true hs)).symm.trans (interpret_mul t ht ha genB_valid)

theorem representedSet_rightWord (w : List Char) {x : G₉} (hx : x ∈ representedSet t ht) :
    x * interpret t ht (wordMatrix w) ∈ representedSet t ht := by
  induction w generalizing x with
  | nil => simpa [wordMatrix] using hx
  | cons c cs ih =>
    rw [wordMatrix]
    split
    · rw [interpret_mul t ht genA_valid (wordMatrix_valid t ht cs),← mul_assoc]
      exact ih (representedSet_rightA t ht hx)
    · rw [interpret_mul t ht genB_valid (wordMatrix_valid t ht cs),← mul_assoc]
      exact ih (representedSet_rightB t ht hx)

theorem representedSet_mul {x y : G₉}
    (hx : x ∈ representedSet t ht) (hy : y ∈ representedSet t ht) :
    x*y ∈ representedSet t ht := by
  obtain ⟨e,he,rfl⟩ := hy
  have hC := table_checked e he
  have heq := (interpret_eq_iff t ht (wordMatrix_valid t ht _) hC.1).mpr hC.2.1
  rw [← heq]
  exact representedSet_rightWord t ht _ hx

/-- An actual subgroup of PSL₂(9). A finite subset containing the identity
and closed under multiplication is already a subgroup. -/
noncomputable def sixtySubgroup : Subgroup G₉ :=
  subgroupOfIdempotent (representedSet t ht) ⟨1,representedSet_one t ht⟩ (by
    apply le_antisymm
    · rintro _ ⟨x,hx,y,hy,rfl⟩
      exact representedSet_mul t ht hx hy
    · intro x hx
      exact Set.mem_mul.mpr ⟨x,hx,1,representedSet_one t ht,mul_one x⟩)

private theorem list_keys_injective {α β : Type*} (xs : List α) (key : α → β)
    (h : (xs.map key).Nodup) : Function.Injective (fun i : Fin xs.length => key (xs.get i)) := by
  intro i j he
  let i' : Fin (xs.map key).length := ⟨i.val,by simp⟩
  let j' : Fin (xs.map key).length := ⟨j.val,by simp⟩
  have h' : (xs.map key).get i' = (xs.map key).get j' := by
    simpa only [List.get_eq_getElem,List.getElem_map,i',j'] using he
  exact Fin.ext (congrArg (fun x : Fin (xs.map key).length => x.val) (h.injective_get h'))

theorem sixtySubgroup_card : Nat.card (sixtySubgroup t ht) = 60 := by
  classical
  let f (i : Fin table.length) : sixtySubgroup t ht :=
    ⟨interpret t ht (table.get i).matrix, table_mem t ht _ (List.get_mem _ _)⟩
  have hInj : Function.Injective f := by
    intro i j h
    have he : interpret t ht (table.get i).matrix = interpret t ht (table.get j).matrix :=
      congrArg Subtype.val h
    have hs := (interpret_eq_iff t ht
      (table_checked _ (List.get_mem table i)).1 (table_checked _ (List.get_mem table j)).1).mp he
    exact list_keys_injective table (fun e => projectiveKey e.matrix) table_keys_nodup
      (projectiveKey_same hs)
  have hSurj : Function.Surjective f := by
    intro y
    obtain ⟨e,he,hx⟩ := y.property
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
    exact ⟨i,Subtype.ext hx⟩
  rw [← Nat.card_eq_of_bijective f ⟨hInj,hSurj⟩,Nat.card_fin,table_length]

theorem represented_of_interpret_mem (m : NineMatrix) (hm : m.Valid)
    (h : interpret t ht m ∈ representedSet t ht) : represented m = true := by
  obtain ⟨e,he,hx⟩ := h
  exact List.any_eq_true.mpr ⟨e,he,decide_eq_true
    ((interpret_eq_iff t ht hm (table_checked e he).1).mp hx.symm)⟩

theorem represented_conjugate_of_mem {g gi m : NineMatrix}
    (hg : g.Valid) (hgi : gi.Valid) (hm : m.Valid) (he : g.mul gi = NineMatrix.one)
    (h : (interpret t ht g) * (interpret t ht m) * (interpret t ht g)⁻¹ ∈ representedSet t ht) :
    represented (conjugate g gi m) = true := by
  have hInv : interpret t ht gi = (interpret t ht g)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← interpret_mul t ht hg hgi,he,interpret_one]
  apply represented_of_interpret_mem t ht _ (NineMatrix.valid_mul t ht
    (NineMatrix.valid_mul t ht hg hm) hgi)
  rw [interpret_mul t ht (NineMatrix.valid_mul t ht hg hm) hgi,
    interpret_mul t ht hg hm,hInv]
  exact h

/-- Membership in the normal core would survive all three conjugation
tests. The exact finite certificate leaves only the identity class. -/
theorem sixtySubgroup_core : (sixtySubgroup t ht).normalCore = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨e,he,heq⟩ := (sixtySubgroup t ht).normalCore_le hx
  have hv := (table_checked e he).1
  have hConj (g : G₉) : g * interpret t ht e.matrix * g⁻¹ ∈ representedSet t ht := heq.symm ▸ hx g
  have h1 := represented_conjugate_of_mem t ht
    (g:=conjugatorOne) (gi:=conjugatorOneInv) (by decide +kernel) (by decide +kernel)
    hv (by decide +kernel) (hConj _)
  have h2 := represented_conjugate_of_mem t ht
    (g:=conjugatorTwo) (gi:=conjugatorTwoInv) (by decide +kernel) (by decide +kernel)
    hv (by decide +kernel) (hConj _)
  have h3 := represented_conjugate_of_mem t ht
    (g:=conjugatorThree) (gi:=conjugatorThreeInv) (by decide +kernel) (by decide +kernel)
    hv (by decide +kernel) (hConj _)
  have hTest : survives e.matrix = true := by simp [survives,h1,h2,h3]
  have hsame := table_core_checked e he hTest
  have heone := (interpret_eq_iff t ht hv NineMatrix.valid_one).mpr hsame
  exact Subgroup.mem_bot.mpr (heq.symm.trans (heone.trans (interpret_one t ht)))

end NineSubgroup

#print axioms NineSubgroup.sixtySubgroup_card
#print axioms NineSubgroup.sixtySubgroup_core

end HS.AlmostSimple
