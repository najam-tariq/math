module

public import Witness.BinaryUniformOuter
public import Witness.BinaryProjectiveSimple
public import Witness.ProjectiveThreeFourBurnside

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise
namespace HS.AlmostSimple.BinaryGeometry

open BinaryRankOne
variable {n : ℕ}

abbrev ShearRows (n : ℕ) := Multiplicative (V n)

def row (x : ShearRows n) : V (n+1) := Fin.cons 0 x.toAdd

theorem row_orth (x : ShearRows n) : row x ⬝ᵥ Pi.single 0 1=0 := by
  rw [dotProduct_single_one]; rfl

def shear (n : ℕ) : ShearRows n →* BinarySL (n+1) where
  toFun x := element _ _ (row_orth x)
  map_one' := by
    have he : row (1 : ShearRows n) = 0 := by
      funext i
      cases i using Fin.cases <;> rfl
    apply Subtype.ext
    change T _ (row (1 : ShearRows n)) = (1:Mat (n+1))
    simp [he,T]
  map_mul' x y := by
    apply Subtype.ext
    change T _ (row (x*y)) = T _ (row x) * T _ (row y)
    rw [T_mul _ _ _ (row_orth x)]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl

theorem shear_injective (n : ℕ) : Function.Injective (shear n) := by
  intro x y h
  have he : row x = row y := by
    have ht : T (Pi.single 0 1) (row x) = T (Pi.single 0 1) (row y) :=
      congrArg Subtype.val h
    unfold T at ht
    funext i
    simpa [vecMulVec_apply] using congrArg (fun M : Mat (n+1) => M 0 i) (add_left_cancel ht)
  exact Multiplicative.toAdd.injective (funext fun i => congrFun he i.succ)

theorem row_ne_zero {x : ShearRows n} (hx : x≠1) : row x≠0 := by
  intro he
  exact hx (Multiplicative.toAdd.injective (funext fun i => congrFun he i.succ))

theorem shear_conj (x y : ShearRows n) (hx : x≠1) (hy : y≠1) :
    ∃ g : BinarySL (n+1), g * shear n x * g⁻¹ = shear n y := by
  by_cases h : row x = row y
  · refine ⟨1,?_⟩
    rw [one_mul,inv_one,mul_one]
    apply Subtype.ext
    exact congrArg (T (Pi.single 0 1)) h
  obtain ⟨a,ha,ha'⟩ := separate (row_ne_zero hx) h
  obtain ⟨b,hb,hb'⟩ := separate (row_ne_zero hy) (Ne.symm h)
  have hw : row y ⬝ᵥ (a+b)=1 := by rw [dotProduct_add,ha',hb,zero_add]
  have ho : (row x+row y) ⬝ᵥ (a+b)=0 := by
    rw [add_dotProduct,hw,dotProduct_add,ha,hb',add_zero,binary_add_self]
  let g := element _ _ ho
  refine ⟨g, (mul_inv_eq_iff_eq_mul).mpr ?_⟩
  apply Subtype.ext
  let u : V (n+1) := Pi.single 0 1
  change g.val * T u (row x) = T u (row y) * g.val
  have hfix : g.val *ᵥ u=u := by
    rw [mulVec_element,add_dotProduct,row_orth,row_orth,add_zero,zero_smul,add_zero]
  have hrow : row y ᵥ* g.val=row x := by
    change row y ᵥ* (1 + vecMulVec (a+b) (row x+row y)) = _
    rw [vecMul_add,vecMul_one,vecMul_vecMulVec,hw,one_smul,add_left_comm,
      show row y+row y=0 from funext fun i => binary_add_self _,add_zero]
  rw [T,T,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,hfix,hrow]

theorem index_ge (H : Subgroup (BinarySL (n+3))) (hH : H≠⊤) :
    2^(n+2) ≤ H.index := by
  letI := binary_sl_isSimple n
  letI : FaithfulSMul (BinarySL (n+3)) (BinarySL (n+3) ⧸ H) :=
    ⟨fun h => cosetAction_injective_of_simple H hH (Equiv.ext h)⟩
  have he : Nat.card (ShearRows (n+2))=2^(n+2) := by
    rw [Nat.card_congr (Multiplicative.toAdd : ShearRows (n+2) ≃ V (n+2)),Nat.card_fun,
      Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card]
  rw [←he]
  exact degree_ge_of_conjugate_subgroup (α:=BinarySL (n+3) ⧸ H) (shear (n+2))
    (shear_injective _) shear_conj

#print axioms shear_conj
#print axioms index_ge

end HS.AlmostSimple.BinaryGeometry
