module

public import Witness.QuadSplitRankFour

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
open QuadraticMap
namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]

def qscA : Space K E 4 →ₗ[K] Coords K 4 := LinearMap.fst K _ _

def qscB : Space K E 4 →ₗ[K] Coords K 4 :=
  (LinearMap.fst K (Coords K 4) E).comp (LinearMap.snd K (Coords K 4) (Coords K 4 × E))

def qscX : Submodule K (Space K E 4) := LinearMap.ker qscB

def qscIntoX : Coords K 4 →ₗ[K] Space K E 4 where
  toFun a := (a, (0 : Coords K 4), (0 : E))
  map_add' a b := by
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp
  map_smul' c a := by
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp

@[simp] theorem qscIntoX_apply (a : Coords K 4) :
    qscIntoX (K := K) (E := E) a = (a, (0 : Coords K 4), (0 : E)) := rfl

@[simp] theorem qscB_apply (x : Space K E 4) : qscB x = x.2.1 := rfl

@[simp] theorem qscA_apply (x : Space K E 4) : qscA x = x.1 := rfl

@[simp] theorem qscIntoX_qscB (a : Coords K 4) :
    qscB (qscIntoX (K := K) (E := E) a) = 0 := rfl

@[simp] theorem qscIntoX_qscA (a : Coords K 4) :
    qscA (qscIntoX (K := K) (E := E) a) = a := rfl

def qscU (W : Submodule K (Space K E 4)) : Submodule K (Coords K 4) :=
  W.comap qscIntoX

theorem mem_qscU {W : Submodule K (Space K E 4)} {u : Coords K 4} :
    u ∈ qscU W ↔ qscIntoX u ∈ W := by
  rfl

def qscDotB : LinearMap.BilinForm K (Coords K 4) :=
  LinearMap.mk₂ K (fun (x y : Coords K 4) => x ⬝ᵥ y)
    (fun x1 x2 y => add_dotProduct x1 x2 y)
    (fun (c : K) (x y : Coords K 4) => smul_dotProduct c x y)
    (fun x y1 y2 => dotProduct_add x y1 y2)
    (fun (c : K) (x y : Coords K 4) => dotProduct_smul c x y)

@[simp] theorem qscDotB_apply (x y : Coords K 4) :
    qscDotB x y = x ⬝ᵥ y := rfl

theorem qscDotB_nondegenerate : (qscDotB (K := K)).Nondegenerate := by
  constructor
  · intro x hx
    funext i
    have h := hx (Pi.single i (1 : K))
    rw [qscDotB_apply] at h
    simpa [dotProduct, Pi.single_apply] using h
  · intro y hy
    funext i
    have h := hy (Pi.single i (1 : K))
    rw [qscDotB_apply] at h
    rw [dotProduct_comm] at h
    simpa [dotProduct, Pi.single_apply] using h

def qscDotDual : Coords K 4 ≃ₗ[K] Module.Dual K (Coords K 4) :=
  qscDotB.toDual qscDotB_nondegenerate

theorem qscDotDual_apply (y x : Coords K 4) :
    qscDotDual y x = y ⬝ᵥ x := by
  unfold qscDotDual
  rw [LinearMap.BilinForm.toDual_def]
  rfl

def qscAnn (U : Submodule K (Coords K 4)) : Submodule K (Coords K 4) where
  carrier := { y | ∀ u ∈ U, y ⬝ᵥ u = 0 }
  zero_mem' := by
    intro u _
    simp
  add_mem' := by
    intro y z hy hz u hu
    rw [add_dotProduct, hy u hu, hz u hu, add_zero]
  smul_mem' := by
    intro c y hy u hu
    rw [smul_dotProduct, hy u hu, smul_zero]

theorem mem_qscAnn {U : Submodule K (Coords K 4)} {y : Coords K 4} :
    y ∈ qscAnn U ↔ ∀ u ∈ U, y ⬝ᵥ u = 0 := Iff.rfl

theorem qscAnn_anti {U₁ U₂ : Submodule K (Coords K 4)} (h : U₁ ≤ U₂) :
    qscAnn U₂ ≤ qscAnn U₁ := by
  intro y hy u hu
  exact hy u (h hu)

theorem qscAnn_bot : qscAnn (⊥ : Submodule K (Coords K 4)) = ⊤ := by
  ext y
  simp [mem_qscAnn]

theorem qscAnn_mem_dualAnnihilator {U : Submodule K (Coords K 4)} (y : Coords K 4) :
    qscDotDual y ∈ U.dualAnnihilator ↔ y ∈ qscAnn U := by
  rw [Submodule.mem_dualAnnihilator, mem_qscAnn]
  constructor
  · intro h u hu
    have := h u hu
    rwa [qscDotDual_apply] at this
  · intro h u hu
    rw [qscDotDual_apply]
    exact h u hu

theorem qscAnn_finrank (U : Submodule K (Coords K 4)) :
    Module.finrank K (qscAnn U) + Module.finrank K U = 4 := by
  let e : qscAnn U ≃ₗ[K] U.dualAnnihilator :=
    { toFun := fun y => ⟨qscDotDual y.1, (qscAnn_mem_dualAnnihilator y.1).mpr y.2⟩
      invFun := fun φ => ⟨qscDotDual.symm φ.1, by
        rw [← qscAnn_mem_dualAnnihilator]
        rw [LinearEquiv.apply_symm_apply]
        exact φ.2⟩
      map_add' := fun a b => Subtype.ext (map_add qscDotDual a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul qscDotDual c a.1)
      left_inv := fun a => Subtype.ext (LinearEquiv.symm_apply_apply qscDotDual a.1)
      right_inv := fun a => Subtype.ext (LinearEquiv.apply_symm_apply qscDotDual a.1) }
  have h1 : Module.finrank K (qscAnn U) = Module.finrank K U.dualAnnihilator := e.finrank_eq
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have h3 : Module.finrank K (Coords K 4) = 4 := Module.finrank_fin_fun K
  omega

section Split
variable [Subsingleton E]

variable (Q : QuadraticForm K E)

theorem qsc_form_eq (x : Space K E 4) :
    form Q 4 x = x.1 ⬝ᵥ x.2.1 := by
  rw [form_apply]
  have hx : x.2.2 = 0 := Subsingleton.elim _ _
  rw [hx, map_zero, add_zero]

theorem qsc_polar_eq (x y : Space K E 4) :
    polar (form Q 4) x y = x.1 ⬝ᵥ y.2.1 + y.1 ⬝ᵥ x.2.1 := by
  rw [pairing]
  have hx : x.2.2 = 0 := Subsingleton.elim _ _
  have hy : y.2.2 = 0 := Subsingleton.elim _ _
  rw [hx, hy]
  simp

theorem qsc_totsing_polar {W : Submodule K (Space K E 4)}
    (hW : ∀ x ∈ W, form Q 4 x = 0) {x y : Space K E 4}
    (hx : x ∈ W) (hy : y ∈ W) :
    polar (form Q 4) x y = 0 := by
  have hxy := hW (x + y) (W.add_mem hx hy)
  have hx' := hW x hx
  have hy' := hW y hy
  rw [polar, hxy, hx', hy']
  simp

theorem qsc_map_qscB_le_ann {W : Submodule K (Space K E 4)}
    (hW : ∀ x ∈ W, form Q 4 x = 0) :
    W.map qscB ≤ qscAnn (qscU W) := by
  intro y hy
  rw [Submodule.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [mem_qscAnn]
  intro u hu
  have huW : qscIntoX u ∈ W := (mem_qscU).mp hu
  have hp := qsc_totsing_polar Q hW hx huW
  rw [qsc_polar_eq] at hp
  rw [dotProduct_comm]
  simpa [qscIntoX_apply] using hp

theorem qsc_finrank_ker_comp (W : Submodule K (Space K E 4)) :
    Module.finrank K (qscU W) =
      Module.finrank K (LinearMap.ker (qscB.comp W.subtype)) := by
  let f : W →ₗ[K] Coords K 4 := qscB.comp W.subtype
  let e : LinearMap.ker f ≃ₗ[K] qscU W :=
    { toFun := fun z => ⟨qscA z.1.1, by
        rw [mem_qscU]
        have hz : qscB z.1.1 = 0 := z.2
        have hvec : qscIntoX (qscA z.1.1) = z.1.1 := by
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · simp [qscA_apply, qscB_apply] at hz ⊢
              exact hz.symm
            · exact Subsingleton.elim _ _
        rw [hvec]
        exact z.1.2⟩
      invFun := fun u => ⟨⟨qscIntoX u.1, (mem_qscU).mp u.2⟩, by
          simp [f]⟩
      map_add' := fun a b => Subtype.ext (map_add qscA a.1.1 b.1.1)
      map_smul' := fun c a => Subtype.ext (map_smul qscA c a.1.1)
      left_inv := fun a => by
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · have ha : qscB a.1.1 = 0 := a.2
            simp [qscA_apply, qscB_apply] at ha ⊢
            exact ha.symm
          · exact Subsingleton.elim _ _
      right_inv := fun u => by
        apply Subtype.ext
        simp [qscA_apply] }
  exact e.finrank_eq.symm

theorem qsc_finrank_map_add (W : Submodule K (Space K E 4)) :
    Module.finrank K (W.map qscB) + Module.finrank K (qscU W) =
      Module.finrank K W := by
  let f : W →ₗ[K] Coords K 4 := qscB.comp W.subtype
  have hrange : f.range = W.map qscB := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.1, w.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange] at h1
  have h2 : Module.finrank K (qscU W) =
      Module.finrank K (LinearMap.ker f) := qsc_finrank_ker_comp W
  omega

theorem qsc_map_qscB_eq_ann {W : Submodule K (Space K E 4)}
    (hW : ∀ x ∈ W, form Q 4 x = 0)
    (hdim : Module.finrank K W = 4) :
    W.map qscB = qscAnn (qscU W) := by
  apply Submodule.eq_of_le_of_finrank_eq (qsc_map_qscB_le_ann Q hW)
  have h1 := qsc_finrank_map_add W
  have h2 := qscAnn_finrank (qscU W)
  omega

noncomputable def qscIntoXEquiv (W : Submodule K (Space K E 4)) :
    qscU W ≃ₗ[K] (qscX ⊓ W : Submodule K (Space K E 4)) where
  toFun u := ⟨qscIntoX u.1, by
      constructor
      · change qscB (qscIntoX u.1) = 0
        exact qscIntoX_qscB u.1
      · exact (mem_qscU).mp u.2⟩
  invFun v := ⟨qscA v.1, by
    rw [mem_qscU]
    have hvX : qscB v.1 = 0 := by
      have h := v.2.1
      change qscB v.1 = 0 at h
      exact h
    have hvec : qscIntoX (qscA v.1) = v.1 := by
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · have hv := hvX
          simp [qscA_apply, qscB_apply] at hv ⊢
          exact hv.symm
        · exact Subsingleton.elim _ _
    rw [hvec]
    exact v.2.2⟩
  map_add' := fun a b => Subtype.ext (map_add qscIntoX a.1 b.1)
  map_smul' := fun c a => Subtype.ext (map_smul qscIntoX c a.1)
  left_inv := fun u => by
    apply Subtype.ext
    show qscA (qscIntoX u.1) = u.1
    rw [qscIntoX_qscA]
  right_inv := fun v => by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · have hvX : qscB v.1 = 0 := by
          have h := v.2.1
          change qscB v.1 = 0 at h
          exact h
        simp [qscB_apply] at hvX ⊢
        exact hvX.symm
      · exact Subsingleton.elim _ _

theorem qsc_finrank_inter_X (W : Submodule K (Space K E 4)) :
    Module.finrank K (qscX ⊓ W : Submodule K (Space K E 4)) =
      Module.finrank K (qscU W) :=
  (qscIntoXEquiv W).finrank_eq.symm

end Split

end
end HS.AlmostSimple.Quadratic
