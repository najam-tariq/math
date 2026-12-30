module

public import Witness.EvenReached

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {v u : V} {α : Type} [MulAction (sp B) α] {c : K}

variable [CharP K 2] [Finite K]

theorem four_images [Finite α] (a : Moving B v c α) (u : V) (hq : 4≤Nat.card K) :
    4*Nat.card (Reached B a u) ≤ Nat.card α := by
  classical
  let R := Reached B a u
  choose x hx using (show ∀ i : R, ∃ z, traceBlock B a u z=i.val from fun i => i.property)
  let s := fun i : R => tr B (x i).val 1
  let A := fun (i : R) (r : K) => tr B v r • (s i • a.val)
  have comm (i : R) (t : K) : Commute (s i) (tr B v t) :=
    vec_fix_comm B (perp_tr B (x i)) t
  have step (i : R) (r : K) : A i r=s i • (tr B v r • a.val) := by
    rw [←mul_smul,(comm i r).eq,mul_smul]
  have lift (i : R) (r : K) : ∃ y : Moving B v c α, y.val=A i r ∧ block B v c y=i.val := by
    let b := transport B (perp_tr B (x i)) a
    exact ⟨transport B (tr_fix B v r) b,rfl,
      ((block_eq B v c _ _).mpr ⟨r,rfl⟩).trans (hx i)⟩
  have eq {i j : R} {r t : K} (he : A i r=A j t) : i=j := by
    obtain ⟨b,hb,hb'⟩ := lift i r
    obtain ⟨d,hd,hd'⟩ := lift j t
    exact Subtype.ext (hb'.symm.trans ((congrArg (block B v c)
      (Subtype.ext (hb.trans (he.trans hd.symm)))).trans hd'))
  by_cases h : Function.Injective (fun r : K => tr B v r • a.val)
  · have hi : Function.Injective (fun z : K × R => A z.2 z.1) := by
      rintro ⟨r,i⟩ ⟨t,j⟩ (he : A i r=A j t)
      obtain rfl := eq he
      rw [step,step] at he
      exact Prod.ext (h (MulAction.injective _ he)) rfl
    have ht := Nat.card_le_card_of_injective _ hi
    rw [Nat.card_prod] at ht
    exact (Nat.mul_le_mul_right _ hq).trans ht
  unfold Function.Injective at h
  push Not at h
  obtain ⟨r,t,h,hne⟩ := h
  let d := -t+r
  have hd : d≠0 := by
    intro he
    exact hne (by simpa using (eq_neg_of_add_eq_zero_right he))
  have hf : tr B v d • a.val=a.val := by
    rw [show d=-t+r from rfl,tr_add,←tr_inv,mul_smul,h,inv_smul_smul]
  have hnt : tr B v c ≠ 1 := fun e => a.property
    ((congrArg (fun g : sp B => g • a.val) e).trans (one_smul _ _))
  have hc : c≠0 := fun he => hnt (by rw [he,tr_zero])
  have hv : v≠0 := by
    intro he
    have he' : tr B v c=1 := sp_ext B fun i => by simp [he,tr_apply]
    exact hnt he'
  obtain ⟨b,hb⟩ := evsq (c/d)
  have hb0 : b≠0 := by intro he; exact div_ne_zero hc hd (by rw [←hb,he,zero_pow (by decide)])
  obtain ⟨g,_,hg⟩ := move_in B ⊤ (fun _ _ => Subgroup.mem_top _) hv (smul_ne_zero hb0 hv)
  have hg' : tr B v c*g=g*tr B v d := by
    have ht := conj_tr B g v d
    rw [hg,tr_scale,hb,div_mul_cancel₀ _ hd,mul_inv_eq_iff_eq_mul] at ht
    exact ht.symm
  let T := fun z : Bool × R => A z.2 (if z.1 then c else 0)
  have hi : Function.Injective T := by
    rintro ⟨k,i⟩ ⟨l,j⟩ he
    change A i _=A j _ at he
    obtain rfl := eq he
    rw [step,step] at he
    have ht := MulAction.injective (s i) he
    have hkl : k=l := by
      cases k <;> cases l <;> first | rfl | simp only [Bool.false_eq_true,if_false,if_true,tr_zero,one_smul] at ht
      · exact (a.property ht.symm).elim
      · exact (a.property ht).elim
    exact Prod.ext hkl rfl
  have separate (z w : Bool × R) : T z≠g • T w := by
    obtain ⟨l,i⟩ := z
    obtain ⟨k,j⟩ := w
    obtain ⟨y,hy,_⟩ := lift i (if l then c else 0)
    intro he
    have he' : y.val=g • T (k,j) := hy.trans he
    have h0 : tr B v d • T (k,j)=T (k,j) := by
      change tr B v d • A j _=A j _
      rw [step,←mul_smul,←(comm j d).eq,mul_smul,←mul_smul (tr B v d),←tr_add,add_comm d,
        tr_add,mul_smul,hf]
    apply y.property
    rw [he',←mul_smul,hg',mul_smul,h0]
  let E := fun z : Bool × (Bool × R) => if z.1 then g • T z.2 else T z.2
  have hi' : Function.Injective E := by
    rintro ⟨k,z⟩ ⟨l,w⟩ he
    cases k <;> cases l <;> simp only [E,Bool.false_eq_true,if_false,if_true] at he
    · exact Prod.ext rfl (hi he)
    · exact (separate z w he).elim
    · exact (separate w z he.symm).elim
    · exact Prod.ext rfl (hi (MulAction.injective g he))
  have ht := Nat.card_le_card_of_injective E hi'
  rw [Nat.card_prod,Nat.card_prod,show Nat.card Bool=2 by rw [Nat.card_eq_fintype_card]; decide,
    ←mul_assoc] at ht
  exact ht

#print axioms four_images

end
end HS.AlmostSimple.Polar
