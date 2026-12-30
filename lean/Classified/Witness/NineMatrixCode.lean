module

public import Witness.NineCoefficients

@[expose] public section

open Matrix
open scoped MatrixGroups
namespace HS.AlmostSimple

/-- Four computational coefficients, in row-major order. -/
structure NineMatrix where
  a : NineCoeff
  b : NineCoeff
  c : NineCoeff
  d : NineCoeff
  deriving DecidableEq

namespace NineMatrix

def digits (a b c d : ℕ) : NineMatrix :=
  ⟨NineCoeff.fromDigit a,NineCoeff.fromDigit b,NineCoeff.fromDigit c,NineCoeff.fromDigit d⟩

def one : NineMatrix := ⟨NineCoeff.one,NineCoeff.zero,NineCoeff.zero,NineCoeff.one⟩

def neg (m : NineMatrix) : NineMatrix := ⟨m.a.neg,m.b.neg,m.c.neg,m.d.neg⟩

def mul (m n : NineMatrix) : NineMatrix :=
  ⟨(m.a.mul n.a).add (m.b.mul n.c), (m.a.mul n.b).add (m.b.mul n.d),
    (m.c.mul n.a).add (m.d.mul n.c), (m.c.mul n.b).add (m.d.mul n.d)⟩

def det (m : NineMatrix) : NineCoeff := (m.a.mul m.d).sub (m.b.mul m.c)

def Valid (m : NineMatrix) : Prop := m.det = NineCoeff.one

instance (m : NineMatrix) : Decidable m.Valid := by unfold Valid; infer_instance

def Same (m n : NineMatrix) : Prop := m=n ∨ m.neg=n

instance (m n : NineMatrix) : Decidable (m.Same n) := by unfold Same; infer_instance

noncomputable def eval (t : FieldNine) (m : NineMatrix) : Matrix (Fin 2) (Fin 2) FieldNine :=
  !![m.a.eval t,m.b.eval t;m.c.eval t,m.d.eval t]

@[simp] theorem eval_one (t : FieldNine) : eval t one = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eval,one,Matrix.one_apply]

theorem eval_injective (t : FieldNine) (ht : t^2=-1) : Function.Injective (eval t) := by
  intro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
  have hi := NineCoeff.eval_injective t ht
  have ha : a=a' := hi (congr_fun (congr_fun h 0) 0)
  have hb : b=b' := hi (congr_fun (congr_fun h 0) 1)
  have hc : c=c' := hi (congr_fun (congr_fun h 1) 0)
  have hd : d=d' := hi (congr_fun (congr_fun h 1) 1)
  subst a'; subst b'; subst c'; subst d'; rfl

theorem eval_mul (t : FieldNine) (ht : t^2=-1) (m n : NineMatrix) :
    eval t (m.mul n) = eval t m * eval t n := by
  simp [eval,mul,NineCoeff.eval_mul t ht, Matrix.mul_fin_two]

@[simp] theorem eval_neg (t : FieldNine) (m : NineMatrix) :
    eval t m.neg = -eval t m := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eval,neg]

theorem eval_det (t : FieldNine) (ht : t^2=-1) (m : NineMatrix) :
    m.det.eval t = (eval t m).det := by
  simp [det,eval,NineCoeff.eval_mul t ht,Matrix.det_fin_two_of]

theorem valid_iff (t : FieldNine) (ht : t^2=-1) (m : NineMatrix) :
    m.Valid ↔ (eval t m).det=1 := by
  rw [← eval_det t ht]
  exact (NineCoeff.eval_injective t ht).eq_iff.symm.trans (by rw [NineCoeff.eval_one])

theorem valid_one : one.Valid := by decide +kernel

theorem valid_mul (t : FieldNine) (ht : t^2=-1) {m n : NineMatrix} (hm : m.Valid) (hn : n.Valid) :
    (m.mul n).Valid := by
  rw [valid_iff t ht,eval_mul t ht,Matrix.det_mul,(valid_iff t ht _).mp hm,
    (valid_iff t ht _).mp hn,one_mul]

noncomputable def sl (t : FieldNine) (ht : t^2=-1) (m : NineMatrix) (hm : m.Valid) :
    SL(2,FieldNine) := ⟨eval t m,(valid_iff t ht m).mp hm⟩

noncomputable def psl (t : FieldNine) (ht : t^2=-1) (m : NineMatrix) (hm : m.Valid) :
    PSL(2,FieldNine) := QuotientGroup.mk' _ (sl t ht m hm)

@[simp] theorem psl_one (t : FieldNine) (ht : t^2=-1) :
    psl t ht one valid_one = 1 := by
  unfold psl
  have h : sl t ht one valid_one = 1 := Subtype.ext (eval_one t)
  rw [h,map_one]

theorem psl_mul (t : FieldNine) (ht : t^2=-1) {m n : NineMatrix} (hm : m.Valid) (hn : n.Valid) :
    psl t ht (m.mul n) (valid_mul t ht hm hn) = psl t ht m hm * psl t ht n hn := by
  unfold psl
  have he : sl t ht (m.mul n) (valid_mul t ht hm hn) = sl t ht m hm * sl t ht n hn :=
    Subtype.ext (eval_mul t ht m n)
  rw [he,map_mul]

private noncomputable def minusIdentity : SL(2,FieldNine) :=
  ⟨-1,by rw [Matrix.det_neg,Matrix.det_one,Fintype.card_fin]; norm_num⟩

private theorem minusIdentity_center : minusIdentity ∈ Subgroup.center (SL(2,FieldNine)) := by
  apply SpecialLinearGroup.mem_center_iff.mpr
  refine ⟨-1,by simp [Fintype.card_fin],?_⟩
  change Matrix.scalar (Fin 2) (-1:FieldNine) = -1
  rw [map_neg,map_one]

theorem psl_eq_iff (t : FieldNine) (ht : t^2=-1) {m n : NineMatrix} (hm : m.Valid) (hn : n.Valid) :
    psl t ht m hm = psl t ht n hn ↔ m.Same n := by
  let x := sl t ht m hm
  let y := sl t ht n hn
  constructor
  · intro h
    have hxy : x⁻¹*y ∈ Subgroup.center (SL(2,FieldNine)) :=
      QuotientGroup.eq.mp h
    obtain ⟨a,ha,hs⟩ := SpecialLinearGroup.mem_center_iff.mp hxy
    have hs' : eval t n = eval t m * Matrix.scalar (Fin 2) a := by
      change (y : Matrix (Fin 2) (Fin 2) FieldNine) = (x:Matrix (Fin 2) (Fin 2) FieldNine)*_
      calc
        _ = ((x*(x⁻¹*y) : SL(2,FieldNine)) : Matrix (Fin 2) (Fin 2) FieldNine) := by
          rw [← mul_assoc,mul_inv_cancel,one_mul]
        _ = _ := by rw [SpecialLinearGroup.coe_mul,hs]
    rw [Fintype.card_fin] at ha
    rcases sq_eq_one_iff.mp ha with h1 | h1
    · rw [h1,map_one,mul_one] at hs'
      exact Or.inl ((eval_injective t ht hs').symm)
    · rw [h1,map_neg,map_one,mul_neg,mul_one] at hs'
      exact Or.inr (eval_injective t ht ((eval_neg t m).trans hs'.symm))
  · rintro (he | he)
    · subst n; rfl
    · have he' : y=x*minusIdentity := Subtype.ext (by
        change eval t n = eval t m * (-1)
        rw [← he,eval_neg,mul_neg,mul_one])
      have hz : QuotientGroup.mk' (Subgroup.center (SL(2,FieldNine))) minusIdentity = 1 :=
        (QuotientGroup.eq_one_iff minusIdentity).mpr minusIdentity_center
      change QuotientGroup.mk' _ x = QuotientGroup.mk' _ y
      rw [he',map_mul,hz,mul_one]

end NineMatrix

#print axioms NineMatrix.eval_injective
#print axioms NineMatrix.psl_mul
#print axioms NineMatrix.psl_eq_iff

end HS.AlmostSimple
