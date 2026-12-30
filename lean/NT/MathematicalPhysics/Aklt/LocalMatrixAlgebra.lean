import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.PosDef

open Finset Matrix
open scoped Matrix Kronecker

namespace AKLT.LocalAlgebra

variable {X K : Type*} [DecidableEq X]

/-- Computational coordinates for the tensor factors at exactly the
sites of S. For physical spin z/2, K is Fin (z+1). -/
abbrev Config (K : Type*) (S : Finset X) := S → K

abbrev LocalMatrix (K : Type*) (S : Finset X) := Matrix (Config K S) (Config K S) ℂ

abbrev Outside (S T : Finset X) := {x : T // x.val ∉ S}

def restrict {S T : Finset X} (h : S⊆T) (x : Config K T) : Config K S :=
  fun a => x ⟨a.val,h a.property⟩

def outside {S T : Finset X} (x : Config K T) : Outside S T → K := fun a => x a.val

def paste {S T : Finset X} (a : Config K S) (b : Outside S T → K) : Config K T :=
  fun x => if hx : x.val∈S then a ⟨x.val,hx⟩ else b ⟨x,hx⟩

@[simp] theorem restrict_paste {S T : Finset X} (h : S⊆T)
    (a : Config K S) (b : Outside S T → K) : restrict h (paste a b)=a := by
  funext x
  simp [restrict,paste,x.property]

@[simp] theorem outside_paste {S T : Finset X}
    (a : Config K S) (b : Outside S T → K) : outside (paste a b)=b := by
  funext x
  simp [outside,paste,x.property]

@[simp] theorem paste_restrict_outside {S T : Finset X} (h : S⊆T) (a : Config K T) :
    paste (restrict h a) (outside (S:=S) a) = a := by
  funext x
  by_cases hx : x.val∈S <;> simp [paste,restrict,outside,hx]

/-- The exact splitting of the finite tensor basis into the selected
region and its complement. -/
def configSplit {S T : Finset X} (h : S⊆T) : Config K T ≃ Config K S × (Outside S T → K) where
  toFun x := (restrict h x,outside x)
  invFun x := paste x.1 x.2
  left_inv := paste_restrict_outside h
  right_inv x := Prod.ext (restrict_paste h x.1 x.2) (outside_paste x.1 x.2)

variable [DecidableEq K] [Fintype K]

/-- Include a local matrix by tensoring with the identity on the
complement. The chosen tensor order is the literal basis split. -/
def lift {S T : Finset X} (h : S⊆T) (A : LocalMatrix K S) : LocalMatrix K T :=
  (A ⊗ₖ (1 : Matrix (Outside S T → K) (Outside S T → K) ℂ)).submatrix
    (configSplit h) (configSplit h)

omit [Fintype K] in
theorem lift_apply {S T : Finset X} (h : S⊆T) (A : LocalMatrix K S) (x y : Config K T) :
    lift h A x y = if ∀ t : T, t.val∉S → x t=y t then A (restrict h x) (restrict h y) else 0 := by
  classical
  have he : outside (S:=S) x=outside y ↔ ∀ t : T, t.val∉S → x t=y t :=
    ⟨fun h t ht => congrFun h ⟨t,ht⟩,fun h => funext (fun t => h t.val t.property)⟩
  change A (restrict h x) (restrict h y) *
    (1 : Matrix (Outside S T → K) (Outside S T → K) ℂ) (outside x) (outside y) = _
  rw [Matrix.one_apply]
  by_cases hp : outside (S:=S) x=outside y
  · rw [if_pos hp,if_pos (he.mp hp),mul_one]
  · rw [if_neg hp,if_neg (fun h => hp (he.mpr h)),mul_zero]

omit [Fintype K] in
@[simp] theorem lift_one {S T : Finset X} (h : S⊆T) : lift h (1 : LocalMatrix K S)=1 := by
  unfold lift
  rw [one_kronecker_one,submatrix_one_equiv]

@[simp] theorem lift_mul {S T : Finset X} (h : S⊆T) (A B : LocalMatrix K S) :
    lift h (A*B)=lift h A * lift h B := by
  unfold lift
  rw [submatrix_mul_equiv,←mul_kronecker_mul,Matrix.one_mul]

omit [Fintype K] in
@[simp] theorem lift_add {S T : Finset X} (h : S⊆T) (A B : LocalMatrix K S) :
    lift h (A+B)=lift h A + lift h B := by
  rw [lift,add_kronecker,submatrix_add]
  rfl

omit [Fintype K] in
@[simp] theorem lift_smul {S T : Finset X} (h : S⊆T) (c : ℂ) (A : LocalMatrix K S) :
    lift h (c • A)=c • lift h A := by
  rw [lift,smul_kronecker,submatrix_smul]
  rfl

omit [Fintype K] in
@[simp] theorem lift_conjTranspose {S T : Finset X} (h : S⊆T) (A : LocalMatrix K S) :
    lift h Aᴴ=(lift h A)ᴴ := by
  unfold lift
  rw [conjTranspose_submatrix,conjTranspose_kronecker,conjTranspose_one]

omit [Fintype K] in
@[simp] theorem lift_id {S : Finset X} (A : LocalMatrix K S) :
    lift (show S⊆S from Subset.rfl) A=A := by
  ext x y
  rw [lift_apply,if_pos (fun t ht => (ht t.property).elim)]
  rfl

omit [DecidableEq X] [DecidableEq K] [Fintype K] in
@[simp] theorem restrict_restrict {S T U : Finset X} (h : S⊆T) (g : T⊆U) (x : Config K U) :
    restrict h (restrict g x)=restrict (h.trans g) x := rfl

omit [Fintype K] in
theorem lift_trans {S T U : Finset X} (h : S⊆T) (g : T⊆U) (A : LocalMatrix K S) :
    lift g (lift h A)=lift (h.trans g) A := by
  classical
  ext x y
  have he : (∀ t : U, t.val∉S → x t=y t) ↔
      (∀ t : U, t.val∉T → x t=y t) ∧
      (∀ t : T, t.val∉S → restrict g x t=restrict g y t) := by
    constructor
    · intro hx
      exact ⟨fun t ht => hx t (fun ht' => ht (h ht')),
        fun t ht => hx ⟨t.val,g t.property⟩ ht⟩
    · rintro ⟨hx,hy⟩ t ht
      by_cases ht' : t.val∈T
      · exact hy ⟨t.val,ht'⟩ ht
      · exact hx t ht'
  simp only [lift_apply,restrict_restrict,he]
  split_ifs <;> simp_all

/-- The canonical inclusion preserves the full local *-algebra structure. -/
def liftAlgHom {S T : Finset X} (h : S⊆T) : LocalMatrix K S →ₐ[ℂ] LocalMatrix K T where
  toFun := lift h
  map_one' := lift_one h
  map_mul' := lift_mul h
  map_zero' := by
    ext i j
    rw [lift_apply]
    split <;> rfl
  map_add' := lift_add h
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]

omit [Fintype K] in
theorem lift_injective [Nonempty K] {S T : Finset X} (h : S⊆T) :
    Function.Injective (lift (K:=K) h) := by
  intro A B he
  ext i j
  let b : Outside S T → K := fun _ => Classical.choice ‹Nonempty K›
  have e := congrArg (fun M : LocalMatrix K T => M (paste i b) (paste j b)) he
  have hp (a : Config K S) : configSplit h (paste a b) = (a,b) :=
    (configSplit h).apply_symm_apply (a,b)
  change (A ⊗ₖ (1 : Matrix (Outside S T → K) (Outside S T → K) ℂ))
      (configSplit h (paste i b)) (configSplit h (paste j b)) =
    (B ⊗ₖ (1 : Matrix (Outside S T → K) (Outside S T → K) ℂ))
      (configSplit h (paste i b)) (configSplit h (paste j b)) at e
  rw [hp,hp] at e
  simpa only [kronecker_apply,Matrix.one_apply_eq,mul_one] using e

#print axioms lift_injective
#print axioms configSplit
#print axioms lift_mul
#print axioms lift_conjTranspose
#print axioms lift_trans

end AKLT.LocalAlgebra
