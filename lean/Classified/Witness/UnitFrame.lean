module

public import Witness.UnitHyper

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {d n q : ℕ}

def pick (K : Type) [Field K] (f : Fin d → Fin n) : Rect K n d :=
  Matrix.of fun i j => (Pi.single (f j) 1 : Vec K n) i

theorem pair_entry (f g : Fin d → Fin n) (i j : Fin d) :
    ((pick K f)ᴴ*pick K g) i j=star ((Pi.single (f i) 1 : Vec K n) (g j)) := by
  change star (Pi.single (f i) 1 : Vec K n) ⬝ᵥ Pi.single (g j) 1=_
  rw [dotProduct_single_one]; rfl

theorem pick_same (f : Fin d → Fin n) (hf : Function.Injective f) :
    (pick K f)ᴴ*pick K f=1 := by
  ext i j
  rw [pair_entry]
  by_cases he : i=j
  · subst j
    rw [Pi.single_eq_same,star_one,Matrix.one_apply_eq]
  rw [Pi.single_eq_of_ne (hf.ne (Ne.symm he)),star_zero,Matrix.one_apply_ne he]

theorem pick_other (f g : Fin d → Fin n) (h : ∀ i j, g j≠f i) :
    (pick K f)ᴴ*pick K g=0 := by
  ext i j
  rw [pair_entry,Pi.single_eq_of_ne (h i j),star_zero,Matrix.zero_apply]

theorem two_norms [Finite K] (h : FieldSize K q) :
    ∃ b c : K, norm b= -1 ∧ norm c= -1 ∧ b≠c := by
  haveI : Nontrivial {x : K // norm x= -1} :=
    Finite.one_lt_card_iff_nontrivial.mp (by
      rw [norm_card h (by simp : star (-1:K)= -1) (by simp)]
      have := h.two
      omega)
  obtain ⟨b,c,he⟩ := exists_pair_ne {x : K // norm x= -1}
  exact ⟨b.val,c.val,b.property,c.property,fun hh => he (Subtype.ext hh)⟩

theorem plane_nonempty [Finite K] (h : FieldSize K q) (hn : 2*d≤n) :
    Nonempty (Plane K n d) := by
  let f : Fin d → Fin n := fun i => ⟨i.val,by omega⟩
  let g : Fin d → Fin n := fun i => ⟨d+i.val,by omega⟩
  have hf : Function.Injective f := fun i j he => Fin.ext (congrArg (fun x : Fin n => x.val) he : i.val=j.val)
  have hg : Function.Injective g := fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  have ho (i j) : g j ≠ f i := by
    intro e
    have hh : d+j.val=i.val := congrArg Fin.val e
    omega
  let M := fun a : K => pick K f + a • pick K g
  have hm (a b : K) : (M a)ᴴ*M b=(1+star a*b) • (1 : Rect K d d) := by
    unfold M
    rw [conjTranspose_add,conjTranspose_smul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,pick_same f hf,
      pick_same g hg,pick_other f g ho,pick_other g f (fun i j => (ho j i).symm),
      smul_zero,smul_zero,add_zero,zero_add,smul_smul,add_smul,one_smul]
  obtain ⟨b,c,hb,hc,he⟩ := two_norms h
  have hz : 1+star c*b≠0 := by
    intro e
    have hc0 : c≠0 := fun hh => neg_ne_zero.mpr one_ne_zero (hc.symm.trans ((norm_zero _).mpr hh))
    exact he (mul_left_cancel₀ (show star c≠0 by simpa using hc0)
      ((eq_neg_of_add_eq_zero_right e).trans hc.symm))
  refine ⟨M b,star ((1+star c*b)⁻¹) • M c,?_,?_,?_⟩
  · rw [hm,show star b*b= -1 from hb,add_neg_cancel,zero_smul]
  · rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,hm,show star c*c= -1 from hc,
      add_neg_cancel,zero_smul,smul_zero,smul_zero]
  rw [conjTranspose_smul,Matrix.smul_mul,star_star,hm,inv_smul_smul₀ hz]

#print axioms plane_nonempty

end
end HS.AlmostSimple.Hermitian
