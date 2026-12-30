module

public import Witness.QuadClassify

set_option backward.privateInPublic true

@[expose] public section

namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E D : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup D] [Module K D]
variable (Q : QuadraticForm K E) (R : QuadraticForm K D)

private theorem map_center_of_mulEquiv' {S T : Type*} [Group S] [Group T] (e : S ≃* T) :
    (Subgroup.center S).map e.toMonoidHom = Subgroup.center T := by
  have hc (g : S) : g ∈ Subgroup.center S ↔ e g ∈ Subgroup.center T := by
    simp only [Subgroup.mem_center_iff]
    constructor
    · intro h y
      obtain ⟨z,rfl⟩ := e.surjective y
      rw [← map_mul, ← map_mul, h]
    · intro h y
      apply e.injective
      simpa only [map_mul] using h (e y)
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (hc x).mp hx
  · intro hg
    exact ⟨e.symm g, (hc _).mpr (by simpa using hg), e.apply_symm_apply g⟩

def omegaCongr (e : orth Q ≃* orth R) : Omega Q ≃* Omega R := by
  refine (e.subgroupMap (commutator (orth Q))).trans (MulEquiv.subgroupCongr ?_)
  change (commutator (orth Q)).map e.toMonoidHom = commutator (orth R)
  rw [map_commutator_eq, MonoidHom.range_eq_top.mpr e.surjective]
  rfl

@[simp] theorem omegaCongr_val (e : orth Q ≃* orth R) (g : Omega Q) :
    (omegaCongr Q R e g).val = e g.val := rfl

def orthProjectCongr (e : orth Q ≃* orth R) :
    project (orth Q) ≃* project (orth R) := by
  exact QuotientGroup.congr (Subgroup.center (commutator (orth Q)))
    (Subgroup.center (commutator (orth R))) (omegaCongr Q R e)
    (map_center_of_mulEquiv' (omegaCongr Q R e))

@[simp] theorem orthProjectCongr_bar (e : orth Q ≃* orth R) (g : Omega Q) :
    orthProjectCongr Q R e (bar Q g) = bar R (omegaCongr Q R e g) := by
  simp [orthProjectCongr, bar, QuotientGroup.congr]

def changeSimilitude (e : E ≃ₗ[K] D) (h : ∀ x, R (e x)=Q x)
    {L : E ≃+ E} {σ : K ≃+* K} {c : K} (hs : Similitude Q L σ c) :
    Similitude R (e.symm.toAddEquiv.trans (L.trans e.toAddEquiv)) σ c := by
  refine ⟨hs.1, fun t y => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    change e (L (e.symm (t • e x))) =
      σ t • e (L (e.symm (e x)))
    rw [(e.symm).map_smul, e.symm_apply_apply, hs.2.1, e.map_smul]
  · obtain ⟨x, rfl⟩ := e.surjective y
    change R (e (L (e.symm (e x)))) = c * σ (R (e x))
    rw [e.symm_apply_apply, h (L x), h x, hs.2.2]

@[simp] theorem simOmega_val {L : E ≃+ E} {σ : K ≃+* K} {c : K}
    (hs : Similitude Q L σ c) (g : Omega Q) :
    (simOmega Q hs g).val = bySim Q hs g.val := rfl

@[simp] theorem changeOrth_apply (e : E ≃ₗ[K] D) (h : ∀ x, R (e x)=Q x)
    (g : orth Q) (y : D) :
    (changeOrth Q R e h g).val y = e (g.val (e.symm y)) := rfl

@[simp] theorem changeSimilitude_apply (e : E ≃ₗ[K] D)
    {L : E ≃+ E} (y : D) :
    (e.symm.toAddEquiv.trans (L.trans e.toAddEquiv)) y = e (L (e.symm y)) := rfl

@[simp] theorem changeSimilitude_symm_apply (e : E ≃ₗ[K] D)
    {L : E ≃+ E} (y : D) :
    (e.symm.toAddEquiv.trans (L.trans e.toAddEquiv)).symm y =
      e (L.symm (e.symm y)) := by
  apply (e.symm.toAddEquiv.trans (L.trans e.toAddEquiv)).injective
  rw [AddEquiv.apply_symm_apply, changeSimilitude_apply]
  rw [e.symm_apply_apply, L.apply_symm_apply, e.apply_symm_apply]

@[simp] theorem asSim_apply {L : E ≃+ E} {σ : K ≃+* K} {c : K}
    (hs : Similitude Q L σ c) (g : orth Q) (x : E) :
    (bySim Q hs g).val x = L (g.val (L.symm x)) := rfl

theorem omegaCongr_sim (e : E ≃ₗ[K] D) (h : ∀ x, R (e x)=Q x)
    {L : E ≃+ E} {σ : K ≃+* K} {c : K} (hs : Similitude Q L σ c) (g : Omega Q) :
    omegaCongr Q R (changeOrth Q R e h) (simOmega Q hs g) =
      simOmega R (changeSimilitude Q R e h hs)
        (omegaCongr Q R (changeOrth Q R e h) g) := by
  apply Subtype.ext
  apply ortho_ext
  intro y
  rw [omegaCongr_val, simOmega_val, changeOrth_apply, asSim_apply]
  rw [simOmega_val, asSim_apply, omegaCongr_val, changeOrth_apply,
    changeSimilitude_symm_apply, changeSimilitude_apply]
  rw [e.symm_apply_apply, e.symm_apply_apply]

#print axioms orthProjectCongr
#print axioms omegaCongr_sim

end
end HS.AlmostSimple.Quadratic
