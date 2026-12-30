module

public import Witness.UnitReflection

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q : ℕ}

theorem sphere_move [Finite K] (h : FieldSize K q) {x y : Vec K n}
    (hx : lengthSq x=1) (hy : lengthSq y=1) :
    ∃ g : U K n, g.val *ᵥ x=y := by
  by_cases he : star y ⬝ᵥ x=1
  · haveI : Nontrivial {a : K // norm a=1} :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [norm_card h (star_one K) one_ne_zero]; have := h.two; omega)
    obtain ⟨⟨b,hb⟩,hb1⟩ := exists_ne (⟨1,by simp [norm]⟩ : {a : K // norm a=1})
    have hb' : b≠1 := fun e => hb1 (Subtype.ext e)
    have hb'' : star b≠1 := fun e => hb' (by simpa using congrArg star e)
    have hl : lengthSq (b • y)=1 := by
      unfold lengthSq
      rw [star_smul,smul_dotProduct,dotProduct_smul,show star y ⬝ᵥ y=1 from hy,
        smul_eq_mul,smul_eq_mul,mul_one]
      exact hb
    obtain ⟨a,ha⟩ := reflect_to hx hl (by
      rw [star_smul,smul_dotProduct,he,smul_eq_mul,mul_one]; exact hb'')
    obtain ⟨c,hc⟩ := reflect_to hl hy (by
      rw [dotProduct_smul,show star y ⬝ᵥ y=1 from hy,smul_eq_mul,mul_one]; exact hb')
    exact ⟨c*a,by rw [Matrix.UnitaryGroup.mul_val,←mulVec_mulVec,ha,hc]⟩
  exact reflect_to hx hy he

def first (K : Type) [Field K] (n : ℕ) : Vec K (n+1) := Pi.single 0 1

theorem first_len : lengthSq (first K n)=1 := by
  rw [lengthSq,first,dotProduct_single_one]
  simp

theorem col_entry (g : U K (n+1)) (i) : (g.val *ᵥ first K n) i=g.val i 0 := by
  rw [first,mulVec_single_one]; rfl

def firstCol (g : U K (n+1)) : Sphere K (n+1) :=
  ⟨g.val *ᵥ first K n,by
    have he := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) K => A 0 0)
      (Matrix.mem_unitaryGroup_iff'.mp g.property)
    change ((g.val)ᴴ * g.val) 0 0 = (1 : Matrix (Fin (n+1)) (Fin (n+1)) K) 0 0 at he
    rw [Matrix.mul_apply] at he
    simpa [lengthSq,dotProduct,col_entry] using he⟩

abbrev Fix (K : Type) [Field K] [StarRing K] (n : ℕ) :=
  {g : U K (n+1) // g.val *ᵥ first K n=first K n}

theorem fiber [Finite K] (h : FieldSize K q) (x : Sphere K (n+1)) :
    Nat.card {g : U K (n+1) // firstCol g=x}=Nat.card (Fix K n) := by
  obtain ⟨a,ha⟩ := sphere_move h first_len x.property
  apply Nat.card_congr
  exact {
    toFun := fun g => ⟨a⁻¹*g.val,by
      have he : g.val.val *ᵥ first K n=x.val := congrArg Subtype.val g.property
      rw [UnitaryGroup.mul_val,←mulVec_mulVec,he,←ha,mulVec_mulVec,←UnitaryGroup.mul_val,
        inv_mul_cancel,UnitaryGroup.one_val,one_mulVec]⟩
    invFun := fun g => ⟨a*g.val,Subtype.ext (by
      change (a*g.val).val *ᵥ first K n=x.val
      rw [UnitaryGroup.mul_val,←mulVec_mulVec,g.property,ha])⟩
    left_inv := fun g => Subtype.ext (mul_inv_cancel_left a g.val)
    right_inv := fun g => Subtype.ext (inv_mul_cancel_left a g.val) }

#print axioms fiber
#print axioms sphere_move
#print axioms firstCol

end
end HS.AlmostSimple.Hermitian
