module

public import Witness.ProjectiveFieldThreeSimple
public import Witness.ProjectiveThreeFourBurnside

@[expose] public section

open Matrix
open scoped MatrixGroups
namespace HS.AlmostSimple.FieldRankOne

variable {K : Type*} [Field K] {n : ℕ}

abbrev ShearRows (K : Type*) [Field K] (n : ℕ) := Multiplicative (V K n)

def row (x : ShearRows K n) : V K (n+1) := Fin.cons 0 x.toAdd

theorem row_orth (x : ShearRows K n) : row x ⬝ᵥ Pi.single 0 1=0 := by
  rw [dotProduct_single_one]; rfl

def shear (K : Type*) [Field K] (n : ℕ) : ShearRows K n →* SL(n+1,K) where
  toFun x := element _ _ (row_orth x)
  map_one' := by
    have he : row (1 : ShearRows K n) = 0 := by
      funext i
      cases i using Fin.cases <;> rfl
    apply Subtype.ext
    change T _ (row (1 : ShearRows K n)) = (1:Mat K (n+1))
    simp [he,T]
  map_mul' x y := by
    apply Subtype.ext
    change T _ (row (x*y)) = T _ (row x) * T _ (row y)
    rw [T_mul _ _ _ (row_orth x)]
    congr 1
    funext i
    cases i using Fin.cases
    · exact (zero_add _).symm
    · rfl

def projectShear (K : Type*) [Field K] (n : ℕ) : ShearRows K n →* PSL(n+1,K) :=
  (project (n+1)).comp (shear K n)

theorem projectShear_injective : Function.Injective (projectShear K n) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  have hZ := (QuotientGroup.eq_one_iff (shear K n x)).mp hx
  obtain ⟨a,_,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hZ
  apply Multiplicative.toAdd.injective
  funext i
  have hi := congrArg (fun M : Mat K (n+1) => M 0 i.succ) he
  change (Matrix.scalar _ a) 0 i.succ =
    (1+vecMulVec (Pi.single 0 1) (row x) : Mat K (n+1)) 0 i.succ at hi
  have hne : (0:Fin (n+1))≠i.succ := (Fin.succ_ne_zero _).symm
  simpa [Matrix.scalar_apply,vecMulVec_apply,hne,row] using hi.symm

/-- If two rows agree at one nonzero coordinate, a transvection
fixing the first basis vector changes one row to the other. -/
theorem shear_step (x y : ShearRows K n) (i : Fin n) (hx : x.toAdd i≠0)
    (he : x.toAdd i = y.toAdd i) : IsConj (shear K n x) (shear K n y) := by
  let u : V K (n+1) := Pi.single 0 1
  let a : V K (n+1) := Pi.single i.succ (x.toAdd i)⁻¹
  have ho : (row x-row y) ⬝ᵥ a=0 := by
    rw [dotProduct_single,Pi.sub_apply]
    change (x.toAdd i-y.toAdd i)*_ = 0
    rw [he,sub_self,zero_mul]
  let g := element _ _ ho
  have hfix : g.val *ᵥ u=u := by
    rw [mulVec_element,sub_dotProduct,row_orth,row_orth,sub_self,zero_smul,add_zero]
  have hrow : row y ᵥ* g.val=row x := by
    have ha : row y ⬝ᵥ a=1 := by
      rw [dotProduct_single]
      change y.toAdd i*(x.toAdd i)⁻¹=1
      rw [←he,mul_inv_cancel₀ hx]
    change row y ᵥ* (1 + vecMulVec a (row x-row y)) = _
    rw [vecMul_add,vecMul_one,vecMul_vecMulVec,ha,one_smul,add_sub_cancel]
  apply isConj_iff.mpr
  refine ⟨g,mul_inv_eq_iff_eq_mul.mpr ?_⟩
  apply Subtype.ext
  change g.val * T u (row x) = T u (row y) * g.val
  rw [T,T,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,hfix,hrow]

theorem shear_to_ones (x : ShearRows K (n+2)) (hx : x≠1) :
    IsConj (shear K (n+2) x) (shear K (n+2) (Multiplicative.ofAdd 1)) := by
  classical
  have hn : ∃ i, x.toAdd i≠0 := by
    by_contra! h
    exact hx (Multiplicative.toAdd.injective (funext h))
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj⟩ := exists_ne i
  let y : ShearRows K (n+2) := Multiplicative.ofAdd (fun k => if k=i then x.toAdd i else 1)
  have h1 : y.toAdd j=1 := by simp [y,hj]
  exact (shear_step x y i hi (by simp [y])).trans
    (shear_step y _ j (h1 ▸ one_ne_zero) h1)

theorem projectShear_conj (x y : ShearRows K (n+2)) (hx : x≠1) (hy : y≠1) :
    ∃ g : PSL(n+3,K), g*projectShear K (n+2) x*g⁻¹=projectShear K (n+2) y := by
  obtain ⟨g,hg⟩ := isConj_iff.mp ((shear_to_ones x hx).trans (shear_to_ones y hy).symm)
  refine ⟨project _ g,?_⟩
  exact (by simpa only [map_mul,map_inv,projectShear,MonoidHom.comp_apply] using congrArg (project (K:=K) (n+3)) hg)

theorem projective_index [Finite K] (hn : 3≤n) (H : Subgroup (PSL(n,K))) (hH : H≠⊤) :
    (Nat.card K)^(n-1) ≤ H.index := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  letI := projective_field_isSimpleGroup (K:=K) (n:=k+3) (by omega)
  letI : FaithfulSMul (PSL(k+3,K)) (PSL(k+3,K) ⧸ H) :=
    ⟨fun h => cosetAction_injective_of_simple H hH (Equiv.ext h)⟩
  have he : Nat.card (ShearRows K (k+2))=Nat.card K^(k+2) := by
    rw [Nat.card_congr (Multiplicative.toAdd : ShearRows K (k+2) ≃ V K (k+2)),
      Nat.card_fun,Nat.card_fin]
  rw [show k+3-1=k+2 by omega,←he]
  exact degree_ge_of_conjugate_subgroup (α:=PSL(k+3,K) ⧸ H) (projectShear K (k+2))
    projectShear_injective projectShear_conj

#print axioms projectShear_injective
#print axioms projectShear_conj
#print axioms projective_index
end HS.AlmostSimple.FieldRankOne
