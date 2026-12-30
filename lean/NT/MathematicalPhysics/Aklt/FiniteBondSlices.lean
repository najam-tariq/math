import NT.MathematicalPhysics.Aklt.FiniteTensorCoordinates

open Finset
open scoped BigOperators Matrix

namespace AKLT.FiniteTensor

open SpinCasimir ManySite

variable {V : Type*} [Fintype V] [LinearOrder V]

abbrev Outside (e : Bond V) := {v : V // v ≠ e.lo ∧ v ≠ e.hi}
abbrev Spectators (e : Bond V) (z : ℕ) := Outside e → Word (Fin z)

def outside (e : Bond V) {z : ℕ} (w : RawWord V z) : Spectators e z :=
  fun v => w v

def pair (e : Bond V) {z : ℕ} (w : RawWord V z) : Word (PairSlots z) :=
  Sum.elim (w e.lo) (w e.hi)

def glue (e : Bond V) {z : ℕ} (a : Spectators e z) (u : Word (PairSlots z)) :
    RawWord V z :=
  fun v => if hv : v=e.lo then u ∘ Sum.inl else
    if hh : v=e.hi then u ∘ Sum.inr else a ⟨v,hv,hh⟩

omit [Fintype V] in
@[simp] theorem glue_lo (e : Bond V) {z : ℕ} (a : Spectators e z) (u : Word (PairSlots z)) :
    glue e a u e.lo = u ∘ Sum.inl := by simp [glue]

omit [Fintype V] in
@[simp] theorem glue_hi (e : Bond V) {z : ℕ} (a : Spectators e z) (u : Word (PairSlots z)) :
    glue e a u e.hi = u ∘ Sum.inr := by simp [glue,e.ne.symm]

omit [Fintype V] in
@[simp] theorem glue_other (e : Bond V) {z : ℕ} (a : Spectators e z)
    (u : Word (PairSlots z)) (v : Outside e) : glue e a u v = a v := by
  simp [glue,v.property.1,v.property.2]

omit [Fintype V] in
@[simp] theorem outside_glue (e : Bond V) {z : ℕ} (a : Spectators e z) (u : Word (PairSlots z)) :
    outside e (glue e a u)=a := by
  funext v
  exact glue_other e a u v

omit [Fintype V] in
@[simp] theorem pair_glue (e : Bond V) {z : ℕ} (a : Spectators e z) (u : Word (PairSlots z)) :
    pair e (glue e a u)=u := by
  funext i
  cases i <;> simp [pair,Function.comp_apply]

omit [Fintype V] in
@[simp] theorem glue_split (e : Bond V) {z : ℕ} (w : RawWord V z) :
    glue e (outside e w) (pair e w)=w := by
  funext v i
  by_cases hl : v=e.lo
  · subst v
    simp [pair,Function.comp_apply]
  · by_cases hh : v=e.hi
    · subst v
      simp [pair,Function.comp_apply]
    · exact congrFun (glue_other e (outside e w) (pair e w) ⟨v,hl,hh⟩) i

/-- Splitting a computational-basis word is a finite equivalence;
there is no approximation or dropping of spectator components. -/
def bondSplit (e : Bond V) (z : ℕ) : (Spectators e z × Word (PairSlots z)) ≃ RawWord V z where
  toFun q := glue e q.1 q.2
  invFun w := (outside e w,pair e w)
  left_inv q := by simp
  right_inv w := glue_split e w

def sectionState (e : Bond V) {z : ℕ} (ψ : State V z) (a : Spectators e z) :
    Amplitude (PairSlots z) := fun u => ψ (glue e a u)

/-- The physical bond projector on the full tensor is the already
checked pair projector tensored with the identity on all spectators. -/
noncomputable def fullBondMatrix (e : Bond V) (z : ℕ) : Matrix (RawWord V z) (RawWord V z) ℂ :=
  fun w u => if outside e w = outside e u then maxSpinProjector (pair e w) (pair e u) else 0

theorem fullBondMatrix_mulVec (e : Bond V) {z : ℕ} (ψ : State V z)
    (a : Spectators e z) (u : Word (PairSlots z)) :
    (fullBondMatrix e z *ᵥ ψ) (glue e a u) =
      (maxSpinProjector *ᵥ sectionState e ψ a) u := by
  classical
  unfold Matrix.mulVec dotProduct
  rw [← (bondSplit e z).sum_comp]
  simp only [Fintype.sum_prod_type,bondSplit,Equiv.coe_fn_mk,fullBondMatrix,
    outside_glue,pair_glue,ite_mul,zero_mul]
  have h (b : Spectators e z) :
      (∑ w : Word (PairSlots z),
        if a=b then maxSpinProjector u w * ψ (glue e b w) else 0) =
      if a=b then (∑ w : Word (PairSlots z), maxSpinProjector u w * ψ (glue e a w)) else 0 := by
    by_cases hb : a=b <;> simp [hb]
  simp_rw [h]
  simp [Finset.sum_ite_eq,sectionState]

theorem fullBondMatrix_kernel_iff_sections (e : Bond V) {z : ℕ} (ψ : State V z) :
    fullBondMatrix e z *ᵥ ψ = 0 ↔ ∀ a, maxSpinProjector *ᵥ sectionState e ψ a = 0 := by
  constructor
  · intro h a
    funext u
    rw [← fullBondMatrix_mulVec e ψ a u,h,Pi.zero_apply,Pi.zero_apply]
  · intro h
    funext w
    rw [← glue_split e w,fullBondMatrix_mulVec,h,Pi.zero_apply,Pi.zero_apply]

theorem fullBondMatrix_hermitian (e : Bond V) (z : ℕ) :
    (fullBondMatrix e z)ᴴ = fullBondMatrix e z := by
  classical
  ext w u
  have h := congrFun (congrFun
    (maxSpinProjector_hermitian (ι:=PairSlots z)) (pair e w)) (pair e u)
  rw [Matrix.conjTranspose_apply] at h ⊢
  by_cases he : outside e w = outside e u
  · simpa [fullBondMatrix,he,eq_comm] using h
  · simp [fullBondMatrix,he,eq_comm]

theorem fullBondMatrix_idempotent (e : Bond V) (z : ℕ) :
    fullBondMatrix e z * fullBondMatrix e z = fullBondMatrix e z := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro w
  rw [← Matrix.mulVec_mulVec]
  funext u
  nth_rewrite 1 2 [← glue_split e u]
  rw [fullBondMatrix_mulVec,fullBondMatrix_mulVec]
  have he : sectionState e (fullBondMatrix e z *ᵥ Pi.single w 1) (outside e u) =
      maxSpinProjector *ᵥ sectionState e (Pi.single w 1) (outside e u) := by
    funext a
    exact fullBondMatrix_mulVec e _ _ _
  rw [he,Matrix.mulVec_mulVec,maxSpinProjector_idempotent]

theorem spectators_count_constant (e : Bond V) {z : ℕ} {ψ : State V z}
    (hψ : LocalSymmetry ψ) (a b : Spectators e z)
    (h : ∀ v : Outside e, downCount (a v)=downCount (b v)) :
    sectionState e ψ a=sectionState e ψ b := by
  funext u
  apply (localSymmetry_iff_counts ψ).mp hψ
  funext v
  by_cases hl : v=e.lo
  · subst v
    simp [occupation]
  · by_cases hh : v=e.hi
    · subst v
      simp [occupation]
    · have ha := glue_other e a u ⟨v,hl,hh⟩
      have hb := glue_other e b u ⟨v,hl,hh⟩
      change downCount (glue e a u v) = downCount (glue e b u v)
      rw [show glue e a u v=a ⟨v,hl,hh⟩ from ha,
        show glue e b u v=b ⟨v,hl,hh⟩ from hb]
      exact h ⟨v,hl,hh⟩

#print axioms fullBondMatrix_mulVec
#print axioms fullBondMatrix_kernel_iff_sections
#print axioms fullBondMatrix_hermitian
#print axioms fullBondMatrix_idempotent

end AKLT.FiniteTensor
