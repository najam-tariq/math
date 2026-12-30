module

public import Witness.ProjectiveFieldSolvable
public import Witness.SolvableQuotient
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

@[expose] public section

open Matrix
open scoped MatrixGroups
namespace HS.AlmostSimple.ProjectiveFull

variable {K : Type} [Field K] {n : ℕ}

abbrev Powers (K : Type) [Field K] (n : ℕ) : Subgroup Kˣ := (powMonoidHom n).range

def detClass (K : Type) [Field K] (n : ℕ) : PGL(n,K) →* (Kˣ ⧸ Powers K n) :=
  ProjGenLinGroup.lift ((QuotientGroup.mk' (Powers K n)).comp GeneralLinearGroup.det) (by
    apply MonoidHom.ext
    intro u
    change QuotientGroup.mk' (Powers K n) (GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) u))=1
    rw [GeneralLinearGroup.det_scalar,Fintype.card_fin]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩)

def fromSL (K : Type) [Field K] (n : ℕ) : SL(n,K) →* PGL(n,K) :=
  ProjGenLinGroup.mk.comp SpecialLinearGroup.toGL

theorem sl_kernel [NeZero n] : (fromSL K n).ker=Subgroup.center (SL(n,K)) := by
  ext g
  change SpecialLinearGroup.toGL g ∈ ProjGenLinGroup.mk.ker ↔ _
  rw [ProjGenLinGroup.ker_mk,GeneralLinearGroup.mem_center_iff_val_mem_range_scalar,
    Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨a,ha⟩
    change Matrix.scalar _ a=g.val at ha
    have h := g.prop
    simp only [←ha,Matrix.scalar_apply,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ] at h
    exact ⟨a,h,ha⟩
  · rintro ⟨a,_,he⟩
    exact ⟨a,he⟩

theorem image : (fromSL K n).range=(detClass K n).ker := by
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    change QuotientGroup.mk' (Powers K n) (GeneralLinearGroup.det (SpecialLinearGroup.toGL g))=1
    rw [show GeneralLinearGroup.det (SpecialLinearGroup.toGL g)=1 from Units.ext g.prop,map_one]
  · obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective x
    intro h
    change QuotientGroup.mk' (Powers K n) (GeneralLinearGroup.det g)=1 at h
    obtain ⟨u,hu⟩ := (QuotientGroup.eq_one_iff (GeneralLinearGroup.det g)).mp h
    change u^n=GeneralLinearGroup.det g at hu
    let a := g*(GeneralLinearGroup.scalar (Fin n) u)⁻¹
    have ha : GeneralLinearGroup.det a = 1 := by
      rw [show a=g*_ from rfl,map_mul,map_inv,GeneralLinearGroup.det_scalar,
        Fintype.card_fin,hu,mul_inv_cancel]
    let b : SL(n,K) := ⟨a.val,by rw [←GeneralLinearGroup.val_det_apply,ha]; rfl⟩
    refine ⟨b,?_⟩
    have he : SpecialLinearGroup.toGL b=a := Units.ext rfl
    change ProjGenLinGroup.mk (SpecialLinearGroup.toGL b) = _
    rw [he,show a=g*_ from rfl,map_mul,map_inv,ProjGenLinGroup.mk_scalar,inv_one,mul_one]

noncomputable def specialEquiv [NeZero n] : (detClass K n).ker ≃* PSL(n,K) := by
  rw [←image]
  exact (QuotientGroup.quotientKerEquivRange (fromSL K n)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq sl_kernel)

variable [Finite K] [NeZero n]

theorem power_quotient_le (K : Type) [Field K] [Finite K] (n : ℕ) [NeZero n] :
    Nat.card (Kˣ ⧸ Powers K n) ≤ n := by
  let f : Kˣ →* Kˣ := powMonoidHom n
  have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup f.range
  have hk := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,mul_comm] at hk
  have he := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=f.range)) (hq.symm.trans hk)
  change Nat.card (Kˣ ⧸ f.range) ≤ n
  rw [he,show f.ker = rootsOfUnity n K from rootsOfUnity_eq_ker.symm]
  exact card_rootsOfUnity K n

theorem quotient_le :
    Nat.card (PGL(n,K) ⧸ (detClass K n).ker) ≤ n := by
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (detClass K n)).toEquiv]
  exact (Nat.card_le_card_of_injective (detClass K n).range.subtype
    Subtype.val_injective).trans (power_quotient_le K n)

theorem quotient_solvable {K : Type} [Field K] {n : ℕ} : Group.IsSolvable (PGL(n,K) ⧸ (detClass K n).ker) := by
  apply Group.isSolvable_of_comm
  intro x y
  let e := QuotientGroup.quotientKerEquivRange (detClass K n)
  apply e.injective
  rw [map_mul,map_mul]
  exact Subtype.ext (mul_comm (e x).val (e y).val)

open FieldRankOne

omit [NeZero n] in
theorem pgl_large (hn : 3≤n) (hq : 3≤Nat.card K)
    (hsize : 2^99 ≤ Nat.card K^(n-1)) : CosetIndexRepetition (PGL(n,K)) := by
  letI : NeZero n := ⟨by omega⟩
  letI : Finite (PGL(n,K)) := Finite.of_surjective ProjGenLinGroup.mk ProjGenLinGroup.mk_surjective
  letI := quotient_solvable (K:=K) (n:=n)
  apply solvable_projective_extension (detClass K n).ker specialEquiv hn hq hsize
  have h : n-1 ≤ (Nat.card K^(n-1)).log2 :=
    (Nat.le_log2 (pow_ne_zero _ (by omega))).mpr (Nat.pow_le_pow_left (by omega) _)
  refine (quotient_le (K:=K) (n:=n)).trans ?_
  unfold bits
  have hle : n ≤ (Nat.card K^(n-1)).log2+1 := by omega
  nlinarith

#print axioms sl_kernel
#print axioms image
#print axioms specialEquiv
#print axioms quotient_le
#print axioms quotient_solvable
#print axioms pgl_large
end HS.AlmostSimple.ProjectiveFull
