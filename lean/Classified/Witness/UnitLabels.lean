module

public import Witness.UnitStepLaw

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

variable {n d q : ℕ} (W : Window K n d)
variable {α : Type} [MulAction (SU K n) α]

def labels (x : α) : AddSubgroup (Vec K d) where
  carrier := {w | held W x w}
  zero_mem' := ⟨1,by rw [map_zero]; exact ⟨0,fun z => by simp⟩,one_smul _ _⟩
  add_mem' := by
    rintro w z ⟨g,hg,h1⟩ ⟨k,hk,h2⟩
    exact ⟨_,step_join W hg hk,by rw [mul_smul,h2,h1]⟩
  neg_mem' := by
    rintro w ⟨g,hg,h1⟩
    exact ⟨g⁻¹,by rw [map_neg]; exact hg.neg W.null (W.perp w),by rw [inv_smul_eq_iff,h1]⟩


def centralFix (x : α) : AddSubgroup (traceZero K) where
  carrier := {t | transvection W.null t • x=x}
  zero_mem' := by
    have he : transvection W.null 0=1 := by
      apply Subtype.ext
      change 1+(0:K) • Matrix.vecMulVec W.v (star W.v)=1
      rw [zero_smul,add_zero]
    change transvection W.null 0 • x=x
    rw [he,one_smul]
  add_mem' := by
    intro a b ha hb
    exact (congrArg (· • x) (tr_add W.null a b)).trans
      ((mul_smul _ _ _).trans ((congrArg (transvection W.null a • ·) hb).trans ha))
  neg_mem' := by
    intro a ha
    change transvection W.null a • x=x at ha
    change transvection W.null (-a) • x=x
    conv_lhs => rhs; rw [←ha]
    rw [←mul_smul,←tr_add,neg_add_cancel]
    have he : transvection W.null 0=1 := by
      apply Subtype.ext
      change 1+(0:K) • Matrix.vecMulVec W.v (star W.v)=1
      rw [zero_smul,add_zero]
    rw [he,one_smul]

theorem labels_bound [Finite K] (h : FieldSize K q) {x : α}
    {t : traceZero K} (ht : t∉centralFix W x) : Nat.card (labels W x) ≤ q^d := by
  apply held_bound h _ _ _ ht
  rintro a ⟨g,hg,h1⟩ b ⟨k,hk,h2⟩
  have he := hg.exch hk W.null (W.perp _) (W.perp _)
  have hh : skewForm (W.L a) (W.L b)=skewForm a b := by
    apply Subtype.ext
    change pair _ _-pair _ _=pair b a-pair a b
    rw [W.iso,W.iso]
  rw [hh] at he
  change transvection _ _ • x=x
  simpa only [mul_smul,h1,h2] using (congrArg (· • x) he).symm

#print axioms labels_bound

end
end HS.AlmostSimple.Hermitian
