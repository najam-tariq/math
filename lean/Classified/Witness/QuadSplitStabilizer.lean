module

public import Witness.QuadAutomorphism
public import Witness.QuadSplitIndex

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
open QuadraticMap
namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (Q : QuadraticForm K E)
variable [Finite K] [Finite E]

/-- An automorphism of a paired quadratic model that carries the
point-translation group to a conjugate is induced by a semilinear
similitude. This variant deliberately includes the split
eight-dimensional case; it is the stabilizer half of the triality
reduction. -/
theorem paired_induced_of_pointGroup (ha : Q.Anisotropic) (d : ℕ)
    (F : MulAut (AxisGroup (form Q (d+2))))
    (hF : ∃ a : AxisGroup (form Q (d+2)),
      ((pointGroup (form Q (d+2)) (twoPairs_form Q d)).map F.toMonoidHom).map
        (MulAut.conj a).toMonoidHom =
        pointGroup (form Q (d+2)) (twoPairs_form Q d)) :
    Induced (plane (form Q (d+2))) F := by
  let Qbig := form Q (d+2)
  have hr : Regular Qbig := form_regular Q (fun x hx _ => ha x hx) (d+2)
  have ht : TransNull (plane Qbig) := plane_trans Qbig hr (form_nonempty Q (d+1))
  have hp : PreservesParameters Qbig (twoPairs_form Q d) := paired_parameters Q ha d
  exact class_induced Qbig (twoPairs_form Q d) hr ht hp F hF

/-- The same statement for automorphisms of `POmega Q (d+3)`, transported
through the plane equivalence. -/
theorem paired_induced_form_of_pointGroup (ha : Q.Anisotropic) (d : ℕ)
    (F : MulAut (POmega Q (d+3)))
    (hF : ∃ a : AxisGroup (form Q (d+2)),
      ((pointGroup (form Q (d+2)) (twoPairs_form Q d)).map
        (conjAut (orthProjectCongr (form Q (d+3)) (plane (form Q (d+2)))
          (changeOrth (form Q (d+3)) (plane (form Q (d+2)))
            (planeEquiv (K:=K) (E:=E) (d+2))
            (fun x => planeEquiv_form Q (d+2) x))) F).toMonoidHom).map
        (MulAut.conj a).toMonoidHom =
        pointGroup (form Q (d+2)) (twoPairs_form Q d)) :
    Induced (form Q (d+3)) F := by
  let R := plane (form Q (d+2))
  let e := planeEquiv (K:=K) (E:=E) (d+2)
  have hform : ∀ x : Space K E (d+3), R (e x) = form Q (d+3) x :=
    fun x => planeEquiv_form Q (d+2) x
  let φ := orthProjectCongr (form Q (d+3)) R (changeOrth (form Q (d+3)) R e hform)
  have hR : Induced R (conjAut φ F) :=
    paired_induced_of_pointGroup (Q := Q) ha d (conjAut φ F) hF
  exact induced_of_change (form Q (d+3)) R e hform F hR

/-- In the split eight-dimensional paired model, stabilizing the conjugacy
class of the point-translation group already places the automorphism in the
similitude image. -/
theorem split_pointGroup_stabilizer_is_similitude (ha : Q.Anisotropic)
    (F : MulAut (POmega Q 4))
    (hF : ∃ a : AxisGroup (form Q 3),
      ((pointGroup (form Q 3) (twoPairs_form Q 1)).map
        (conjAut (orthProjectCongr (form Q 4) (plane (form Q 3))
          (changeOrth (form Q 4) (plane (form Q 3))
            (planeEquiv (K:=K) (E:=E) 3)
            (fun x => planeEquiv_form Q 3 x))) F).toMonoidHom).map
        (MulAut.conj a).toMonoidHom =
        pointGroup (form Q 3) (twoPairs_form Q 1)) :
    ∃ A : SemiSim (form Q 4), simAutHom (form Q 4) A = F := by
  have hInd := paired_induced_form_of_pointGroup (Q := Q) ha 1 F hF
  obtain ⟨L, σ, c, hs, he⟩ := hInd
  let A : SemiSim (form Q 4) :=
    { f := L, σ := σ, c := c, ne := hs.1, smul := hs.2.1, form := hs.2.2 }
  refine ⟨A, ?_⟩
  apply MulEquiv.ext
  intro z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
    (Subgroup.center (Omega (form Q 4))) z
  show simAutFun (form Q 4) A (bar (form Q 4) g) = F (bar (form Q 4) g)
  rw [simAutFun_bar]
  exact (he g).symm

/-- If the lifted image of a point-translation group fixes a singular line,
then the automorphism preserves the point-translation group class. This is
the line case of `QuadRecognition.recognize_line` without the split-eight
exclusion. -/
theorem paired_recognizes_of_fixed_line (ha : Q.Anisotropic) (d : ℕ)
    (F : MulAut (AxisGroup (form Q (d+2))))
    (P : Subgroup (Omega (plane (form Q (d+2)))))
    (hp : IsPGroup (ringChar K) P)
    (W : Submodule K (PlaneSpace K (Space K E (d+2))))
    (hw : ∀ v, v ∈ W ↔
      v ∈ fixedSpace (plane (form Q (d+2))) P ∧ plane (form Q (d+2)) v = 0)
    (hW : Module.finrank K W = 1)
    (hm : P.map (bar (plane (form Q (d+2)))) =
      (pointGroup (form Q (d+2)) (twoPairs_form Q d)).map F.toMonoidHom) :
    ∃ a : AxisGroup (form Q (d+2)),
      ((pointGroup (form Q (d+2)) (twoPairs_form Q d)).map F.toMonoidHom).map
        (MulAut.conj a).toMonoidHom =
        pointGroup (form Q (d+2)) (twoPairs_form Q d) := by
  let Qbig := form Q (d+2)
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  have hnull : ringChar K ∣ Nat.card (Null Qbig) := by
    have hk : ringChar K ∣ Nat.card K := by
      letI := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card]
      exact (prime_dvd_char_iff_dvd_card _).mp dvd_rfl
    rw [null_rec]
    exact dvd_add (dvd_mul_of_dvd_left hk _) (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (hk.trans (dvd_pow_self _ (by omega))) _) _)
  have ho : TransNull (plane Qbig) :=
    plane_trans Qbig (form_regular Q (fun x hx _ => ha x hx) (d+2))
      (form_nonempty Q (d+1))
  obtain ⟨k,hk⟩ := align_left Qbig ho P W hw hW
  let G := F.trans (MulAut.conj (bar (plane Qbig) k))
  refine ⟨bar (plane Qbig) k,?_⟩
  rw [Subgroup.map_map]
  apply line_image Qbig (twoPairs_form Q d) (residual_trans Q ha d) hnull G _ (hp.map _) hk
  rw [move_bar,hm,Subgroup.map_map]
  rfl

/-- The fixed-line branch gives the semilinear-similitude conclusion directly,
with no split-eight exclusion. -/
theorem paired_induced_of_fixed_line (ha : Q.Anisotropic) (d : ℕ)
    (F : MulAut (AxisGroup (form Q (d+2))))
    (P : Subgroup (Omega (plane (form Q (d+2)))))
    (hpP : IsPGroup (ringChar K) P)
    (W : Submodule K (PlaneSpace K (Space K E (d+2))))
    (hw : ∀ v, v ∈ W ↔
      v ∈ fixedSpace (plane (form Q (d+2))) P ∧ plane (form Q (d+2)) v = 0)
    (hW : Module.finrank K W = 1)
    (hm : P.map (bar (plane (form Q (d+2)))) =
      (pointGroup (form Q (d+2)) (twoPairs_form Q d)).map F.toMonoidHom) :
    Induced (plane (form Q (d+2))) F := by
  let Qbig := form Q (d+2)
  have hrec := paired_recognizes_of_fixed_line (Q := Q) ha d F P hpP W hw hW hm
  have hr : Regular Qbig := form_regular Q (fun x hx _ => ha x hx) (d+2)
  have ht : TransNull (plane Qbig) := plane_trans Qbig hr (form_nonempty Q (d+1))
  have hpParam : PreservesParameters Qbig (twoPairs_form Q d) := paired_parameters Q ha d
  exact class_induced Qbig (twoPairs_form Q d) hr ht hpParam F hrec

set_option maxHeartbeats 8000000 in
/-- Every automorphism induced by a semilinear similitude preserves the
conjugacy class of the point-translation group, in every paired model
including split dimension eight. -/
theorem paired_preserves_of_induced (ha : Q.Anisotropic) (d : ℕ)
    (F : MulAut (AxisGroup (form Q (d+2))))
    (hF : Induced (plane (form Q (d+2))) F) :
    ∃ a : AxisGroup (form Q (d+2)),
      ((pointGroup (form Q (d+2)) (twoPairs_form Q d)).map F.toMonoidHom).map
        (MulAut.conj a).toMonoidHom =
        pointGroup (form Q (d+2)) (twoPairs_form Q d) := by
  let Qbig := form Q (d+2)
  let X := Space K E (d+2)
  let R := plane Qbig
  have hr : Regular Qbig := form_regular Q (fun x hx _ => ha x hx) (d+2)
  have h : TwoPairs Qbig := twoPairs_form Q d
  have ht : TransNull Qbig := residual_trans Q ha d
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  have hk : ringChar K ∣ Nat.card K := by
    letI := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card]
    exact (prime_dvd_char_iff_dvd_card _).mp dvd_rfl
  have hnull : ringChar K ∣ Nat.card (Null Qbig) := by
    rw [null_rec]
    exact dvd_add (dvd_mul_of_dvd_left hk _) (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (hk.trans (dvd_pow_self _ (by omega))) _) _)
  have ho : TransNull (plane Qbig) :=
    plane_trans Qbig (form_regular Q (fun x hx _ => ha x hx) (d+2))
      (form_nonempty Q (d+1))
  obtain ⟨L, σ, c, hs, hFbar⟩ := hF
  let U : Subgroup (Omega R) := (translation Qbig h).range
  let P : Subgroup (Omega R) := U.map (simOmega R hs)
  have hpU : IsPGroup (ringChar K) U := by
    rintro ⟨_, x, rfl⟩
    refine ⟨1, Subtype.ext ?_⟩
    rw [Subgroup.coe_pow, pow_one]
    change (translation Qbig h x) ^ ringChar K = 1
    exact translation_pow Qbig h (ringChar K) x
  have hp : IsPGroup (ringChar K) P := by
    rintro ⟨_, g, hg, rfl⟩
    obtain ⟨k, hk⟩ := hpU ⟨g, hg⟩
    refine ⟨k, ?_⟩
    apply Subtype.ext
    change (simOmega R hs g) ^ (ringChar K ^ k) = 1
    rw [← map_pow]
    rw [show g ^ (ringChar K ^ k) = 1 from congrArg Subtype.val hk, map_one]
  have hpoint : pointGroup Qbig h = U.map (bar R) := by
    rw [pointGroup, pointMap, MonoidHom.range_comp]
  have hm : P.map (bar R) = (pointGroup Qbig h).map F.toMonoidHom := by
    rw [hpoint]
    apply Subgroup.ext
    intro y
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨bar R g, ⟨g, hg, rfl⟩, hFbar g⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨simOmega R hs g, ⟨g, hg, rfl⟩, (hFbar g).symm⟩
  let v0 : PlaneSpace K X := L (left K X)
  let W : Submodule K (PlaneSpace K X) := Submodule.span K {v0}
  have hUfix : ∀ v : PlaneSpace K X,
      (v ∈ fixedSpace R U ∧ R v = 0) ↔ ∃ t : K, v = t • left K X := by
    intro v
    constructor
    · rintro ⟨hv, hRv⟩
      have hfix : ∀ x : X, (push Qbig x).val v = v := by
        intro x
        have hg : translation Qbig h (Multiplicative.ofAdd x) ∈ U :=
          ⟨Multiplicative.ofAdd x, rfl⟩
        have hx := hv _ hg
        change (push Qbig x).val v = v at hx
        exact hx
      have hthird : ∀ x : X, v.2.1 • x = 0 := by
        intro x
        have hx := congrArg (fun y : PlaneSpace K X => y.2.2) (hfix x)
        rw [push_eval] at hx
        have hx' : v.2.2 + v.2.1 • x = v.2.2 + 0 := by simpa using hx
        exact add_left_cancel hx'
      obtain ⟨u, b0, w, z, hu, hb0', hub, huw, huz, hbw, hbz, hwz⟩ := h
      have hu0 : u ≠ 0 := by
        intro e
        rw [e] at hub
        simp at hub
      have hb : v.2.1 = 0 := by
        have h1 := hthird u
        rcases smul_eq_zero.mp h1 with h2 | h2
        · exact h2
        · exact (hu0 h2).elim
      have hpol : ∀ x : X, polar Qbig x v.2.2 = 0 := by
        intro x
        have hx := congrArg (fun y : PlaneSpace K X => y.1) (hfix x)
        rw [push_eval] at hx
        have h' : polar Qbig x v.2.2 + Qbig x * v.2.1 = 0 := by
          have hc := congrArg (fun t : K => v.1 - t) hx
          simpa using hc
        simpa [hb] using h'
      have hQt : Qbig v.2.2 = 0 := by
        rw [plane_eval, hb, mul_zero, zero_add] at hRv
        exact hRv
      have ht0 : v.2.2 = 0 :=
        hr v.2.2 hQt (fun y => by rw [polar_comm]; exact hpol y)
      refine ⟨v.1, ?_⟩
      ext <;> simp [left, hb, ht0]
    · rintro ⟨t, rfl⟩
      constructor
      · intro g hg
        obtain ⟨x, rfl⟩ := hg
        change (push Qbig x.toAdd).val (t • left K X) = t • left K X
        rw [push_eval]
        simp [left]
      · rw [plane_eval]
        simp [left]
  have hmem : ∀ v : PlaneSpace K X,
      (v ∈ fixedSpace R P ↔ L.symm v ∈ fixedSpace R U) := by
    intro v
    constructor
    · intro hv g hg
      have h1 := hv (simOmega R hs g) ⟨g, hg, rfl⟩
      have h2 := sim_apply R hs g (L.symm v)
      rw [L.apply_symm_apply] at h2
      exact L.injective (h2.symm.trans (h1.trans (L.apply_symm_apply v).symm))
    · intro hw g hg
      obtain ⟨g0, hg0, rfl⟩ := hg
      have h2 := hw g0 hg0
      rw [show v = L (L.symm v) from (L.apply_symm_apply v).symm]
      rw [sim_apply R hs g0 (L.symm v), h2]
  have hRzero : ∀ v : PlaneSpace K X, (R v = 0 ↔ R (L.symm v) = 0) := by
    intro v
    constructor
    · intro hv0
      have h1 := hs.2.2 (L.symm v)
      rw [L.apply_symm_apply] at h1
      rw [hv0] at h1
      have hc0 := (mul_eq_zero.mp h1.symm).resolve_left hs.1
      exact σ.injective (hc0.trans (map_zero σ).symm)
    · intro hv0
      have h1 := hs.2.2 (L.symm v)
      rw [L.apply_symm_apply, hv0, map_zero, mul_zero] at h1
      exact h1
  have hfixP : ∀ v : PlaneSpace K X, (v ∈ fixedSpace R P ∧ R v = 0) ↔ v ∈ W := by
    intro v
    constructor
    · rintro ⟨hv, hRv⟩
      obtain ⟨t, ht⟩ := (hUfix (L.symm v)).mp ⟨(hmem v).mp hv, (hRzero v).mp hRv⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨σ t, ?_⟩
      rw [show v = L (L.symm v) from (L.apply_symm_apply v).symm, ht, hs.2.1 t (left K X)]
    · intro hvW
      rw [Submodule.mem_span_singleton] at hvW
      obtain ⟨a, ha⟩ := hvW
      have hsym : L.symm v = σ.symm a • left K X := by
        apply L.injective
        rw [L.apply_symm_apply, hs.2.1, RingEquiv.apply_symm_apply]
        exact ha.symm
      exact ⟨(hmem v).mpr ((hUfix (L.symm v)).mpr ⟨σ.symm a, hsym⟩).1,
        (hRzero v).mpr ((hUfix (L.symm v)).mpr ⟨σ.symm a, hsym⟩).2⟩
  have hv0 : v0 ≠ 0 := by
    intro h0
    have hl : left K X = 0 := by
      apply L.injective
      rw [map_zero]
      exact h0
    exact one_ne_zero (α := K) (congrArg (fun z : PlaneSpace K X => z.1) hl)
  have hWfin : Module.finrank K W = 1 := finrank_span_singleton hv0
  obtain ⟨k, hk⟩ := align_left Qbig ho P W (fun v => (hfixP v).symm) hWfin
  let G := F.trans (MulAut.conj (bar (plane Qbig) k))
  refine ⟨bar (plane Qbig) k, ?_⟩
  rw [Subgroup.map_map]
  apply line_image Qbig (twoPairs_form Q d) (residual_trans Q ha d) hnull G _ (hp.map _) hk
  rw [move_bar, hm, Subgroup.map_map]
  rfl


/-- The point-translation stabilizer condition is equivalent to being
induced by a semilinear similitude, in every paired model including split
dimension eight. -/
theorem paired_stabilizer_iff_induced (ha : Q.Anisotropic) (d : ℕ)
    (F : MulAut (AxisGroup (form Q (d+2)))) :
    (∃ a : AxisGroup (form Q (d+2)),
      ((pointGroup (form Q (d+2)) (twoPairs_form Q d)).map F.toMonoidHom).map
        (MulAut.conj a).toMonoidHom =
        pointGroup (form Q (d+2)) (twoPairs_form Q d)) ↔
    Induced (plane (form Q (d+2))) F := by
  constructor
  · intro h
    let Qbig := form Q (d+2)
    have hr : Regular Qbig := form_regular Q (fun x hx _ => ha x hx) (d+2)
    have ht : TransNull (plane Qbig) := plane_trans Qbig hr (form_nonempty Q (d+1))
    have hpParam : PreservesParameters Qbig (twoPairs_form Q d) := paired_parameters Q ha d
    exact class_induced Qbig (twoPairs_form Q d) hr ht hpParam F h
  · exact paired_preserves_of_induced Q ha d F

/-- In the split eight-dimensional model, the stabilizer of the
conjugacy class of the point-translation group inside `MulAut (POmega Q 4)`
is exactly the semilinear-similitude image. -/
theorem split_pointGroup_stabilizer_iff_similitude (ha : Q.Anisotropic)
    (F : MulAut (POmega Q 4)) :
    (∃ a : AxisGroup (form Q 3),
      ((pointGroup (form Q 3) (twoPairs_form Q 1)).map
        (conjAut (orthProjectCongr (form Q 4) (plane (form Q 3))
          (changeOrth (form Q 4) (plane (form Q 3))
            (planeEquiv (K:=K) (E:=E) 3)
            (fun x => planeEquiv_form Q 3 x))) F).toMonoidHom).map
        (MulAut.conj a).toMonoidHom =
        pointGroup (form Q 3) (twoPairs_form Q 1)) ↔
    ∃ A : SemiSim (form Q 4), simAutHom (form Q 4) A = F := by
  constructor
  · exact split_pointGroup_stabilizer_is_similitude Q ha F
  · rintro ⟨A, rfl⟩
    let e := planeEquiv (K:=K) (E:=E) 3
    let hform : ∀ x : Space K E 4, plane (form Q 3) (e x) = form Q 4 x :=
      fun x => planeEquiv_form Q 3 x
    let φ := orthProjectCongr (form Q 4) (plane (form Q 3))
      (changeOrth (form Q 4) (plane (form Q 3)) e hform)
    have hInd : Induced (plane (form Q 3)) (conjAut φ (simAutFun (form Q 4) A)) := by
      refine ⟨e.symm.toAddEquiv.trans (A.f.trans e.toAddEquiv), A.σ, A.c,
        changeSimilitude (form Q 4) (plane (form Q 3)) e hform A.toSimilitude, ?_⟩
      intro g
      let g0 := (omegaCongr (form Q 4) (plane (form Q 3))
        (changeOrth (form Q 4) (plane (form Q 3)) e hform)).symm g
      have harg : bar (plane (form Q 3)) g =
          φ (bar (form Q 4) g0) := by
        rw [orthProjectCongr_bar]
        exact congrArg (bar (plane (form Q 3)))
          (MulEquiv.apply_symm_apply (omegaCongr (form Q 4) (plane (form Q 3))
            (changeOrth (form Q 4) (plane (form Q 3)) e hform)) g)
      rw [harg, conjAut_apply, simAutFun_bar]
      rw [orthProjectCongr_bar]
      rw [omegaCongr_sim (form Q 4) (plane (form Q 3)) e hform A.toSimilitude g0]
      have hg0 : omegaCongr (form Q 4) (plane (form Q 3))
          (changeOrth (form Q 4) (plane (form Q 3)) e hform) g0 = g :=
        MulEquiv.apply_symm_apply _ g
      rw [hg0]
    exact paired_preserves_of_induced Q ha 1 _ hInd


/-- The point-translation subgroup transported to `POmega Q 4` through the
split eight-dimensional plane equivalence. -/
def splitPointGroup : Subgroup (POmega Q 4) :=
  (pointGroup (form Q 3) (twoPairs_form Q 1)).map
    (orthProjectCongr (form Q 4) (plane (form Q 3))
      (changeOrth (form Q 4) (plane (form Q 3))
        (planeEquiv (K:=K) (E:=E) 3)
        (fun x => planeEquiv_form Q 3 x))).symm.toMonoidHom

/-- Conjugation by a group equivalence commutes with mapping subgroups. -/
private theorem map_conj_map_equiv {A B : Type*} [Group A] [Group B]
    (φ : A ≃* B) (P : Subgroup A) (a : A) :
    (P.map φ.toMonoidHom).map (MulAut.conj (φ a)).toMonoidHom =
      (P.map (MulAut.conj a).toMonoidHom).map φ.toMonoidHom := by
  apply Subgroup.ext
  intro y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨a * x * a⁻¹, ⟨x, hx, rfl⟩, by
      change φ (a * x * a⁻¹) = φ a * φ x * (φ a)⁻¹
      rw [map_mul, map_mul, map_inv]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨φ x, ⟨x, hx, rfl⟩, by
      change φ a * φ x * (φ a)⁻¹ = φ (a * x * a⁻¹)
      rw [map_mul, map_mul, map_inv]⟩

/-- The class stabilizer of the transported point-translation group in
`POmega Q 4` is the semilinear-similitude image. -/
theorem splitPointGroup_stabilizer_iff_similitude (ha : Q.Anisotropic)
    (F : MulAut (POmega Q 4)) :
    (∃ a : POmega Q 4,
      ((splitPointGroup Q).map F.toMonoidHom).map (MulAut.conj a).toMonoidHom =
        splitPointGroup Q) ↔
    ∃ A : SemiSim (form Q 4), simAutHom (form Q 4) A = F := by
  let e := planeEquiv (K:=K) (E:=E) 3
  let hform : ∀ x : Space K E 4, plane (form Q 3) (e x) = form Q 4 x :=
    fun x => planeEquiv_form Q 3 x
  let φ := orthProjectCongr (form Q 4) (plane (form Q 3))
    (changeOrth (form Q 4) (plane (form Q 3)) e hform)
  let U : Subgroup (AxisGroup (form Q 3)) := pointGroup (form Q 3) (twoPairs_form Q 1)
  have hV : splitPointGroup Q = U.map φ.symm.toMonoidHom := rfl
  have hmap : ∀ P : Subgroup (POmega Q 4),
      (P.map F.toMonoidHom).map φ.toMonoidHom =
        (P.map φ.toMonoidHom).map (conjAut φ F).toMonoidHom := by
    intro P
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    apply MonoidHom.ext
    intro x
    change φ (F x) = conjAut φ F (φ x)
    rw [conjAut_apply]
  have hVφ : (splitPointGroup Q).map φ.toMonoidHom = U := by
    rw [hV, Subgroup.map_map]
    have hcomp : φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id (AxisGroup (form Q 3)) := by
      apply MonoidHom.ext
      intro x
      exact φ.apply_symm_apply x
    rw [hcomp, Subgroup.map_id]
  have key : (∃ a : POmega Q 4,
      ((splitPointGroup Q).map F.toMonoidHom).map (MulAut.conj a).toMonoidHom =
        splitPointGroup Q) ↔
      ∃ b : AxisGroup (form Q 3),
        ((U).map (conjAut φ F).toMonoidHom).map (MulAut.conj b).toMonoidHom = U := by
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨φ a, ?_⟩
      have h := congrArg (fun P : Subgroup (POmega Q 4) => P.map φ.toMonoidHom) ha
      try dsimp only at h
      rw [← map_conj_map_equiv φ ((splitPointGroup Q).map F.toMonoidHom) a] at h
      rw [hmap (splitPointGroup Q), hVφ] at h
      exact h
    · rintro ⟨b, hb⟩
      refine ⟨φ.symm b, ?_⟩
      apply Subgroup.map_injective (f := φ.toMonoidHom) φ.injective
      rw [← map_conj_map_equiv φ ((splitPointGroup Q).map F.toMonoidHom) (φ.symm b)]
      rw [φ.apply_symm_apply, hmap (splitPointGroup Q), hVφ]
      rw [hb]
  rw [key]
  exact split_pointGroup_stabilizer_iff_similitude Q ha F

/-- In the outer automorphism group of `POmega Q 4`, membership in
`simOuter Q 4` is exactly the existence of a representative stabilizing the
transported point-translation conjugacy class. -/
theorem splitPointGroup_outer_stabilizer (ha : Q.Anisotropic)
    (F : OuterAut (POmega Q 4)) :
    (∃ F0 : MulAut (POmega Q 4),
      QuotientGroup.mk' (innerAut (POmega Q 4)) F0 = F ∧
      ∃ a : POmega Q 4,
        ((splitPointGroup Q).map F0.toMonoidHom).map (MulAut.conj a).toMonoidHom =
          splitPointGroup Q) ↔
    F ∈ simOuter Q 4 := by
  constructor
  · rintro ⟨F0, hF0, hpres⟩
    obtain ⟨A, hA⟩ := (splitPointGroup_stabilizer_iff_similitude Q ha F0).mp hpres
    unfold simOuter
    exact MonoidHom.mem_range.mpr ⟨A, by
      change QuotientGroup.mk' (innerAut (POmega Q 4)) (simAutHom (form Q 4) A) = F
      rw [hA, hF0]⟩
  · intro hF
    unfold simOuter at hF
    obtain ⟨A, hA⟩ := MonoidHom.mem_range.mp hF
    refine ⟨simAutHom (form Q 4) A, hA, ?_⟩
    exact (splitPointGroup_stabilizer_iff_similitude Q ha _).mpr ⟨A, rfl⟩


#print axioms paired_induced_of_pointGroup
#print axioms paired_induced_form_of_pointGroup
#print axioms split_pointGroup_stabilizer_is_similitude
#print axioms paired_recognizes_of_fixed_line
#print axioms paired_induced_of_fixed_line
#print axioms paired_preserves_of_induced
#print axioms paired_stabilizer_iff_induced
#print axioms split_pointGroup_stabilizer_iff_similitude
#print axioms splitPointGroup_stabilizer_iff_similitude
#print axioms splitPointGroup_outer_stabilizer

end
end HS.AlmostSimple.Quadratic
