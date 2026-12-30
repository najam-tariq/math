module

public import Witness.QuadTransport

@[expose] public section

namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {K E D : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup D] [Module K D]
variable (Q : QuadraticForm K E) (R : QuadraticForm K D)

theorem changeOrth_symm (e : E ≃ₗ[K] D) (h : ∀ x, R (e x)=Q x)
    (hsym : ∀ y, Q (e.symm y)=R y) :
    (changeOrth Q R e h).symm = changeOrth R Q e.symm hsym := by
  apply MulEquiv.ext
  intro g
  apply (changeOrth Q R e h).injective
  rw [MulEquiv.apply_symm_apply]
  apply ortho_ext
  intro x
  rw [changeOrth_apply, changeOrth_apply]
  simp

theorem omegaCongr_symm (e : E ≃ₗ[K] D) (h : ∀ x, R (e x)=Q x)
    (hsym : ∀ y, Q (e.symm y)=R y) :
    (omegaCongr Q R (changeOrth Q R e h)).symm =
      omegaCongr R Q (changeOrth R Q e.symm hsym) := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  rw [omegaCongr_val]
  have happ := MulEquiv.apply_symm_apply (omegaCongr Q R (changeOrth Q R e h)) g
  have hval : (changeOrth Q R e h) ((omegaCongr Q R (changeOrth Q R e h)).symm g).val = g.val := by
    have hh := congrArg (fun z : Omega R => z.val) happ
    simpa only [omegaCongr_val] using hh
  have ha : ((omegaCongr Q R (changeOrth Q R e h)).symm g).val =
      (changeOrth Q R e h).symm g.val := by
    rw [← hval]
    simp
  rw [ha, changeOrth_symm Q R e h hsym]

def conjAut {A B : Type*} [Group A] [Group B] (φ : A ≃* B) (F : MulAut A) : MulAut B :=
  φ.symm.trans (F.trans φ)

theorem conjAut_apply {A B : Type*} [Group A] [Group B] (φ : A ≃* B) (F : MulAut A) (x : A) :
    conjAut φ F (φ x) = φ (F x) := by
  change φ (F (φ.symm (φ x))) = φ (F x)
  rw [φ.symm_apply_apply]

theorem induced_of_change (e : E ≃ₗ[K] D) (h : ∀ x, R (e x)=Q x)
    (F : MulAut (project (orth Q)))
    (hF : Induced R (conjAut (orthProjectCongr Q R (changeOrth Q R e h)) F)) :
    Induced Q F := by
  let e_h := changeOrth Q R e h
  let φ := orthProjectCongr Q R e_h
  let F' := conjAut φ F
  obtain ⟨L', σ, c, hs', h'⟩ := hF
  have hsym : ∀ y : D, Q (e.symm y)=R y := fun y => by
    rw [← h (e.symm y), e.apply_symm_apply]
  let e_s := changeOrth R Q e.symm hsym
  let L : E ≃+ E := e.toAddEquiv.trans (L'.trans e.symm.toAddEquiv)
  have hs : Similitude Q L σ c := changeSimilitude R Q e.symm hsym hs'
  refine ⟨L, σ, c, hs, fun g => ?_⟩
  apply φ.injective
  have hF'eq : F' (φ (bar Q g)) = φ (F (bar Q g)) := conjAut_apply φ F (bar Q g)
  rw [← hF'eq]
  rw [orthProjectCongr_bar Q R e_h g]
  rw [h' (omegaCongr Q R e_h g)]
  rw [orthProjectCongr_bar Q R e_h (simOmega Q hs g)]
  have hsymmOmega := omegaCongr_symm Q R e h hsym
  let g' := omegaCongr Q R e_h g
  have hcomp2 : omegaCongr R Q e_s g' = g := by
    apply (omegaCongr Q R e_h).injective
    have h1 : omegaCongr R Q e_s g' = (omegaCongr Q R e_h).symm g' := by
      rw [hsymmOmega]
    rw [h1, MulEquiv.apply_symm_apply]
  have hsim0 := omegaCongr_sim R Q e.symm hsym hs' g'
  rw [hcomp2] at hsim0
  have hsim : omegaCongr R Q e_s (simOmega R hs' g') = simOmega Q hs g := hsim0
  have hgoal : omegaCongr Q R e_h (simOmega Q hs g) = simOmega R hs' g' := by
    calc omegaCongr Q R e_h (simOmega Q hs g)
        = omegaCongr Q R e_h (omegaCongr R Q e_s (simOmega R hs' g')) := by rw [hsim]
      _ = omegaCongr Q R e_h ((omegaCongr Q R e_h).symm (simOmega R hs' g')) := by rw [hsymmOmega]
      _ = simOmega R hs' g' := by rw [MulEquiv.apply_symm_apply]
  rw [hgoal]

#print axioms induced_of_change

section FormClassify

variable [Finite K] [Finite E]

noncomputable def planeEquiv (n : ℕ) :
    Space K E (n+1) ≃ₗ[K] PlaneSpace K (Space K E n) where
  toFun x := (x.1 0, x.2.1 0, ((fun i => x.1 i.succ), (fun i => x.2.1 i.succ), x.2.2))
  invFun y := (Fin.cons y.1 y.2.2.1, Fin.cons y.2.1 y.2.2.2.1, y.2.2.2.2)
  map_add' x y := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · funext i; rfl
        · apply Prod.ext
          · funext i; rfl
          · rfl
  map_smul' a x := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · funext i; rfl
        · apply Prod.ext
          · funext i; rfl
          · rfl
  left_inv x := by
    apply Prod.ext
    · funext i; cases i using Fin.cases <;> rfl
    · apply Prod.ext
      · funext i; cases i using Fin.cases <;> rfl
      · rfl
  right_inv y := by
    rcases y with ⟨a, b, x, y', z⟩
    apply Prod.ext
    · simp
    · apply Prod.ext
      · simp
      · apply Prod.ext
        · funext i; simp
        · apply Prod.ext
          · funext i; simp
          · rfl

omit [Finite K] [Finite E] in
theorem planeEquiv_apply (n : ℕ) (x : Space K E (n+1)) :
    planeEquiv (K:=K) (E:=E) n x =
      (x.1 0, x.2.1 0, ((fun i => x.1 i.succ), (fun i => x.2.1 i.succ), x.2.2)) := rfl

omit [Finite K] [Finite E] in
theorem planeEquiv_form (n : ℕ) (x : Space K E (n+1)) :
    plane (form Q n) (planeEquiv (K:=K) (E:=E) n x) = form Q (n+1) x := by
  rw [planeEquiv_apply, plane_eval, form_apply, form_apply]
  simp only [dotProduct]
  rw [Fin.sum_univ_succ]
  ring

theorem paired_induced_form (ha : Q.Anisotropic) (d : ℕ)
    (he : ¬(d+3=4 ∧ Module.finrank K E=0)) :
    ∀ F : MulAut (POmega Q (d+3)), Induced (form Q (d+3)) F := by
  intro F
  let R := plane (form Q (d+2))
  have hR : ∀ F' : MulAut (project (orth R)), Induced R F' :=
    paired_induced Q ha d he
  let e := planeEquiv (K:=K) (E:=E) (d+2)
  have hform : ∀ x : Space K E (d+3), R (e x) = form Q (d+3) x :=
    fun x => planeEquiv_form Q (d+2) x
  let φ := orthProjectCongr (form Q (d+3)) R (changeOrth (form Q (d+3)) R e hform)
  exact induced_of_change (form Q (d+3)) R e hform F (hR (conjAut φ F))

#print axioms paired_induced_form

theorem paired_induced_all (ha : Q.Anisotropic) (k : ℕ) (hk : 3 ≤ k)
    (he : ¬(k=4 ∧ Module.finrank K E=0)) :
    ∀ F : MulAut (POmega Q k), Induced (form Q k) F := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d+3 := ⟨k-3, by omega⟩
  exact paired_induced_form Q ha d he

#print axioms paired_induced_all


end FormClassify

end
end HS.AlmostSimple.Quadratic
