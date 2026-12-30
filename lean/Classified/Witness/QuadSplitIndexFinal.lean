module

public import Witness.QuadSplitAutOrbit

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement Pointwise
open QuadraticMap

namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section OrbitBasics

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Finite K] [Finite V]
variable (q : QuadraticForm K V)

theorem orbitSet_symm {W W' : Submodule K V} (h : W' ∈ orbitSet q W) :
    W ∈ orbitSet q W' := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g⁻¹, ?_⟩
  rw [hg, ← Submodule.map_comp]
  have hid : ((g⁻¹).val.val : V →ₗ[K] V).comp (g.val.val : V →ₗ[K] V) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact LinearEquiv.symm_apply_apply (g.val.val) x
  rw [hid, Submodule.map_id]

theorem orbitSet_trans {W1 W2 W3 : Submodule K V}
    (h12 : W2 ∈ orbitSet q W1) (h23 : W3 ∈ orbitSet q W2) :
    W3 ∈ orbitSet q W1 := by
  obtain ⟨g, hg⟩ := h12
  obtain ⟨k, hk⟩ := h23
  refine ⟨k * g, ?_⟩
  rw [hk, hg, ← Submodule.map_comp]
  rfl

end OrbitBasics

section PlaneCover

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
variable (Q : QuadraticForm K E)

private theorem card_le_two_eq_of_ne_one {M : Type} [Group M] [Finite M]
    (h : Nat.card M ≤ 2) {x y : M} (hx : x ≠ 1) (hy : y ≠ 1) : x = y := by
  by_contra hne
  have h1x : (1 : M) ≠ x := fun h => hx h.symm
  have h1y : (1 : M) ≠ y := fun h => hy h.symm
  have hset : ({1, x, y} : Set M).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hx.symm, hy.symm]), Set.ncard_pair hne]
  have hle : ({1, x, y} : Set M).ncard ≤ (Set.univ : Set M).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _)
  have hle' : 3 ≤ Nat.card M := by
    rw [← hset]
    calc ({1, x, y} : Set M).ncard ≤ (Set.univ : Set M).ncard := hle
      _ = Nat.card M := Set.ncard_univ M
  omega

/-- If the derived orthogonal group has index at most two, then two maximal
totally singular four-spaces in different derived orbits cover all maximal
totally singular four-spaces in the plane model. -/
theorem plane_orbit_cover (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0)
    (h2 : (Omega (plane (form Q 3))).index ≤ 2)
    {W0 W1 : Submodule K (PlaneSpace K (Space K E 3))}
    (hW0tot : ∀ x ∈ W0, plane (form Q 3) x = 0) (hW0d : Module.finrank K W0 = 4)
    (hW1tot : ∀ x ∈ W1, plane (form Q 3) x = 0) (hW1d : Module.finrank K W1 = 4)
    (hsep : W1 ∉ orbitSet (plane (form Q 3)) W0)
    {W : Submodule K (PlaneSpace K (Space K E 3))}
    (hWtot : ∀ x ∈ W, plane (form Q 3) x = 0) (hWd : Module.finrank K W = 4) :
    W ∈ orbitSet (plane (form Q 3)) W0 ∨
      W ∈ orbitSet (plane (form Q 3)) W1 := by
  classical
  let q8 := plane (form Q 3)
  obtain ⟨g0, hg0⟩ := plane_orth_transitive (Q := Q) hfin hW0tot hWtot hW0d hWd
  obtain ⟨g1, hg1⟩ := plane_orth_transitive (Q := Q) hfin hW0tot hW1tot hW0d hW1d
  have hg1not : g1 ∉ Omega q8 := by
    intro hmem
    exact hsep ⟨⟨g1, hmem⟩, by simpa using hg1.symm⟩
  by_cases hg0mem : g0 ∈ Omega q8
  · exact Or.inl ⟨⟨g0, hg0mem⟩, by simpa using hg0.symm⟩
  · right
    have hqcard : Nat.card (orth q8 ⧸ Omega q8) ≤ 2 := by
      rw [← Subgroup.index_eq_card]
      exact h2
    let qa : orth q8 ⧸ Omega q8 := QuotientGroup.mk' (Omega q8) g0
    let qb : orth q8 ⧸ Omega q8 := QuotientGroup.mk' (Omega q8) g1
    have hqa : qa ≠ 1 := by
      intro h
      exact hg0mem ((QuotientGroup.eq_one_iff g0).mp h)
    have hqb : qb ≠ 1 := by
      intro h
      exact hg1not ((QuotientGroup.eq_one_iff g1).mp h)
    have heq : qa = qb := card_le_two_eq_of_ne_one hqcard hqa hqb
    have hmem : g0 * g1⁻¹ ∈ Omega q8 := by
      apply (QuotientGroup.eq_one_iff (g0 * g1⁻¹)).mp
      change QuotientGroup.mk' (Omega q8) g0 *
        (QuotientGroup.mk' (Omega q8) g1)⁻¹ = 1
      rw [show QuotientGroup.mk' (Omega q8) g0 = qa from rfl,
        show QuotientGroup.mk' (Omega q8) g1 = qb from rfl, heq]
      simp
    let k : Omega q8 := ⟨g0 * g1⁻¹, hmem⟩
    refine ⟨k, ?_⟩
    show W = W1.map (k.val.val : PlaneSpace K (Space K E 3) →ₗ[K]
      PlaneSpace K (Space K E 3))
    rw [← hg1, ← Submodule.map_comp]
    have hval : (k.val.val : PlaneSpace K (Space K E 3) →ₗ[K]
          PlaneSpace K (Space K E 3)).comp
          (g1.val : PlaneSpace K (Space K E 3) →ₗ[K] PlaneSpace K (Space K E 3)) =
        (g0.val : PlaneSpace K (Space K E 3) →ₗ[K] PlaneSpace K (Space K E 3)) := by
      apply LinearMap.ext
      intro x
      change (g0 * g1⁻¹ : orth q8).val (g1.val x) = g0.val x
      have hmul : (g0 * g1⁻¹ : orth q8) * g1 = g0 := by group
      have hx := congrArg (fun z : orth q8 => z.val (g1.val x)) hmul
      simpa [act_mul] using hx
    rw [hval]
    exact hg0.symm

end PlaneCover

section OrbitBound

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
variable (Q : QuadraticForm K E)

private abbrev q8 (Q : QuadraticForm K E) := plane (form Q 3)

abbrev x0Class (Q : QuadraticForm K E) :
    Set (Subgroup (AxisGroup (form Q 3))) :=
  conjClass (pointGroup (form Q 3) (twoPairs_form Q 1))

noncomputable def orbitBit
    (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0)
    (W0 : Submodule K (PlaneSpace K (Space K E 3)))
    (C : Set (Subgroup (AxisGroup (form Q 3))))
    (hC : C ∈ MulAction.orbit (MulAut (AxisGroup (form Q 3))) (x0Class Q)) :
    Option Bool := by
  classical
  exact if hx : C = x0Class Q then none
  else
    let hex := (orbit_plane_subset (Q := Q) ha hfin C hC).resolve_left hx
    let P := Classical.choose hex
    let W := Classical.choose (Classical.choose_spec hex)
    some (decide (W ∈ orbitSet (plane (form Q 3)) W0))

theorem orbitBit_eq_none_iff
    (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0)
    (W0 : Submodule K (PlaneSpace K (Space K E 3)))
    (C : Set (Subgroup (AxisGroup (form Q 3))))
    (hC : C ∈ MulAction.orbit (MulAut (AxisGroup (form Q 3))) (x0Class Q)) :
    orbitBit Q ha hfin W0 C hC = none ↔ C = x0Class Q := by
  unfold orbitBit
  split_ifs with hx
  · simp [hx]
  · simp [hx]

theorem orbitBit_eq_some_data
    (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0)
    (W0 : Submodule K (PlaneSpace K (Space K E 3)))
    (C : Set (Subgroup (AxisGroup (form Q 3))))
    (hC : C ∈ MulAction.orbit (MulAut (AxisGroup (form Q 3))) (x0Class Q))
    {b : Bool}
    (hb : orbitBit Q ha hfin W0 C hC = some b) :
    ∃ (P : Subgroup (Omega (plane (form Q 3))))
      (W : Submodule K (PlaneSpace K (Space K E 3))),
      IsPGroup (ringChar K) P ∧ Module.finrank K W = 4 ∧
      (∀ w ∈ W, plane (form Q 3) w = 0) ∧
      (∀ v, v ∈ W ↔ v ∈ fixedSpace (plane (form Q 3)) P ∧ plane (form Q 3) v = 0) ∧
      P.map (Omega (plane (form Q 3))).subtype = pointwiseStabilizer (plane (form Q 3)) W ∧
      C = conjClass (P.map (bar (plane (form Q 3)))) ∧
      (b = true ↔ W ∈ orbitSet (plane (form Q 3)) W0) := by
  classical
  unfold orbitBit at hb
  by_cases hx : C = x0Class Q
  · simp [hx] at hb
  · simp [hx] at hb
    let hex := (orbit_plane_subset (Q := Q) ha hfin C hC).resolve_left hx
    let P := Classical.choose hex
    let hP := Classical.choose_spec hex
    let W := Classical.choose hP
    have hW := Classical.choose_spec hP
    obtain ⟨hPp, h4, hwtot, hwfix, hpfix, hCeq⟩ := hW
    refine ⟨P, W, hPp, h4, hwtot, hwfix, hpfix, hCeq, ?_⟩
    have hb' : decide (W ∈ orbitSet (plane (form Q 3)) W0) = b := by
      simpa [hex, P, hP, W] using hb
    rw [← hb']
    simp

theorem orbitBit_some_ne_none
    (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0)
    (W0 : Submodule K (PlaneSpace K (Space K E 3)))
    (C : Set (Subgroup (AxisGroup (form Q 3))))
    (hC : C ∈ MulAction.orbit (MulAut (AxisGroup (form Q 3))) (x0Class Q))
    {b : Bool}
    (hb : orbitBit Q ha hfin W0 C hC = some b) :
    C ≠ x0Class Q := by
  intro hCeq
  have hnone : orbitBit Q ha hfin W0 C hC = none :=
    (orbitBit_eq_none_iff Q ha hfin W0 C hC).mpr hCeq
  rw [hb] at hnone
  simp at hnone

/-- In characteristic two the orbit of the point-translation conjugacy class
in the plane model has at most three points. -/
theorem orbit_ncard_le_three_of_char_two
    (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0) (h2zero : (2 : K) = 0) :
    (MulAction.orbit (MulAut (AxisGroup (form Q 3))) (x0Class Q)).ncard ≤ 3 := by
  classical
  let q := plane (form Q 3)
  obtain ⟨W0, W1, hW0tot, hW0d, hW1tot, hW1d, hsep⟩ :=
    exists_separated_plane_char_two (Q := Q) ha hfin h2zero
  have hidx : (Omega q).index ≤ 2 :=
    omega_index_plane_le_two_of_char_two (Q := Q) ha hfin h2zero
  let O := MulAction.orbit (MulAut (AxisGroup (form Q 3))) (x0Class Q)
  let f : Set (Subgroup (AxisGroup (form Q 3))) → Option Bool := fun C =>
    if hC : C ∈ O then orbitBit Q ha hfin W0 C hC else none
  have hf_inj : Set.InjOn f O := by
    intro C hC C' hC' heq
    have heq' : orbitBit Q ha hfin W0 C hC = orbitBit Q ha hfin W0 C' hC' := by
      simpa [f, hC, hC'] using heq
    cases hCopt : orbitBit Q ha hfin W0 C hC with
    | none =>
        have hC'none : orbitBit Q ha hfin W0 C' hC' = none := by
          rw [← heq']; exact hCopt
        have hxC : C = x0Class Q := (orbitBit_eq_none_iff Q ha hfin W0 C hC).mp hCopt
        have hxC' : C' = x0Class Q :=
          (orbitBit_eq_none_iff Q ha hfin W0 C' hC').mp hC'none
        rw [hxC, hxC']
    | some b =>
        have hC'some : orbitBit Q ha hfin W0 C' hC' = some b := by
          rw [← heq']; exact hCopt
        obtain ⟨P, W, hPp, hWd, hWtot, hWfix, hPfix, hCeq, hbit⟩ :=
          orbitBit_eq_some_data Q ha hfin W0 C hC hCopt
        obtain ⟨P', W', hP'p, hW'd, hW'tot, hW'fix, hP'fix, hC'eq, hbit'⟩ :=
          orbitBit_eq_some_data Q ha hfin W0 C' hC' hC'some
        have hWclass : W' ∈ orbitSet q W := by
          by_cases hb : b = true
          · have hW0 : W ∈ orbitSet q W0 := hbit.mp hb
            have hW0' : W' ∈ orbitSet q W0 := hbit'.mp hb
            exact orbitSet_trans q (orbitSet_symm q hW0) hW0'
          · have hbfalse : b = false := by cases b <;> simp [hb]
            have hW0 : W ∉ orbitSet q W0 := by
              intro hmem
              have : b = true := hbit.mpr hmem
              rw [hbfalse] at this
              simp at this
            have hW0' : W' ∉ orbitSet q W0 := by
              intro hmem
              have : b = true := hbit'.mpr hmem
              rw [hbfalse] at this
              simp at this
            have hW1 : W ∈ orbitSet q W1 := by
              rcases plane_orbit_cover (Q := Q) ha hfin hidx hW0tot hW0d hW1tot hW1d
                hsep hWtot hWd with h | h
              · exact absurd h hW0
              · exact h
            have hW1' : W' ∈ orbitSet q W1 := by
              rcases plane_orbit_cover (Q := Q) ha hfin hidx hW0tot hW0d hW1tot hW1d
                hsep hW'tot hW'd with h | h
              · exact absurd h hW0'
              · exact h
            exact orbitSet_trans q (orbitSet_symm q hW1) hW1'
        have hconj := (pointwiseStabilizer_orbit_iff (Q := Q) P P' hPp hP'p hPfix hP'fix
          hWfix hW'fix).mpr hWclass
        obtain ⟨a, haeq⟩ := hconj
        have hmem : P'.map (bar q) ∈ conjClass (P.map (bar q)) :=
          ⟨a, haeq.symm⟩
        have hcc : conjClass (P'.map (bar q)) = conjClass (P.map (bar q)) :=
          conjClass_eq_iff.mpr hmem
        rw [hCeq, hC'eq, hcc]
  have hfin := Set.ncard_le_ncard_of_injOn (s := O) (t := (Set.univ : Set (Option Bool)))
    f (fun _ _ => Set.mem_univ _) hf_inj
  have h3 : (Set.univ : Set (Option Bool)).ncard = 3 := by
    rw [Set.ncard_univ]
    rw [Nat.card_eq_fintype_card]
    decide
  rw [h3] at hfin
  exact hfin

end OrbitBound

section NonTwo

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
variable (Q : QuadraticForm K E)

private def omegaConj (g : orth (plane (form Q 3))) : Omega (plane (form Q 3)) →* Omega (plane (form Q 3)) where
  toFun x := ⟨g * x.val * g⁻¹, (inferInstance : (Omega (plane (form Q 3))).Normal).conj_mem x.val x.property g⟩
  map_one' := by
    apply Subtype.ext
    change g * (1 : orth (plane (form Q 3))) * g⁻¹ = 1
    group
  map_mul' x y := by
    apply Subtype.ext
    change g * (x.val * y.val) * g⁻¹ = (g * x.val * g⁻¹) * (g * y.val * g⁻¹)
    group

private theorem omegaConj_val (g : orth (plane (form Q 3))) (x : Omega (plane (form Q 3))) :
    (omegaConj (Q := Q) g x).val = g * x.val * g⁻¹ := rfl

private theorem fixedSpace_omegaConj (g : orth (plane (form Q 3))) (P : Subgroup (Omega (plane (form Q 3)))) :
    fixedSpace (plane (form Q 3)) (P.map (omegaConj (Q := Q) g)) =
      (fixedSpace (plane (form Q 3)) P).map (g.val : PlaneSpace K (Space K E 3) →ₗ[K]
        PlaneSpace K (Space K E 3)) := by
  ext v
  constructor
  · intro hv
    refine ⟨g.val.symm v, ?_, g.val.apply_symm_apply v⟩
    · intro p hp
      have hmem : omegaConj (Q := Q) g p ∈ P.map (omegaConj (Q := Q) g) :=
        Subgroup.mem_map_of_mem _ hp
      have hfix := hv (omegaConj (Q := Q) g p) hmem
      change ((omegaConj (Q := Q) g p).val.val) v = v at hfix
      have hcoe : ((omegaConj (Q := Q) g p).val.val) v =
          g.val (p.val.val (g.val.symm v)) := by
        rw [omegaConj_val]
        change ((g * p.val * g⁻¹ : orth (plane (form Q 3))).val) v = _
        rw [act_mul, act_mul]
        rfl
      rw [hcoe] at hfix
      have := congrArg g.val.symm hfix
      simpa using this
  · rintro ⟨u, hu, rfl⟩
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Subgroup.mem_map.mp hx
    change ((omegaConj (Q := Q) g p).val.val) (g.val u) = g.val u
    have hcoe : ((omegaConj (Q := Q) g p).val.val) (g.val u) =
        g.val (p.val.val u) := by
      rw [omegaConj_val]
      change ((g * p.val * g⁻¹ : orth (plane (form Q 3))).val) (g.val u) = _
      rw [act_mul, act_mul]
      change g.val (p.val.val ((g⁻¹ : orth (plane (form Q 3))).val (g.val u))) =
        g.val (p.val.val u)
      have hinv : (g⁻¹ : orth (plane (form Q 3))).val = g.val.symm := rfl
      rw [hinv, g.val.symm_apply_apply]
    rw [hcoe, hu p hp]

private theorem map_omegaConj_subtype_eq (g : orth (plane (form Q 3))) (P : Subgroup (Omega (plane (form Q 3)))) :
    (P.map (omegaConj (Q := Q) g)).map (Omega (plane (form Q 3))).subtype =
      (P.map (Omega (plane (form Q 3))).subtype).map (MulAut.conj g).toMonoidHom := by
  rw [Subgroup.map_map]
  have hcomp : (Omega (plane (form Q 3))).subtype.comp (omegaConj (Q := Q) g) =
      (MulAut.conj g).toMonoidHom.comp (Omega (plane (form Q 3))).subtype := by
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    rfl
  rw [hcomp, ← Subgroup.map_map]

private theorem isPGroup_map_omegaConj {p : ℕ} {P : Subgroup (Omega (plane (form Q 3)))}
    (hP : IsPGroup p P) (g : orth (plane (form Q 3))) :
    IsPGroup p (P.map (omegaConj (Q := Q) g)) := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  obtain ⟨n, hn⟩ := hP ⟨y, hy⟩
  have hy' : y ^ p ^ n = 1 := by
    simpa using congrArg Subtype.val hn
  refine ⟨n, Subtype.ext ?_⟩
  change (omegaConj (Q := Q) g y) ^ (p ^ n) = 1
  rw [← map_pow, show y ^ (p ^ n) = 1 from hy', map_one]

private def conjAutOrth (g : orth (plane (form Q 3))) : MulAut (AxisGroup (form Q 3)) :=
  simAutHom (plane (form Q 3)) (orthSemiSimHom (plane (form Q 3)) g)

private theorem conjAutOrth_bar (g : orth (plane (form Q 3))) (p : Omega (plane (form Q 3))) :
    conjAutOrth (Q := Q) g (bar (plane (form Q 3)) p) = bar (plane (form Q 3)) (omegaConj (Q := Q) g p) := by
  change simAutFun (plane (form Q 3)) (orthSemiSimHom (plane (form Q 3)) g) (bar (plane (form Q 3)) p) = _
  rw [simAutFun_bar (Q := plane (form Q 3)) (orthSemiSimHom (plane (form Q 3)) g) p]
  have h := simOmega_orthSemiSim (Q := plane (form Q 3)) g p
  have h' : simOmega (plane (form Q 3)) (orthSemiSimHom (plane (form Q 3)) g).toSimilitude p =
      omegaConj (Q := Q) g p := by
    apply Subtype.ext
    exact congrArg Subtype.val h
  rw [h']

private theorem map_bar_conjAutOrth (g : orth (plane (form Q 3))) (P : Subgroup (Omega (plane (form Q 3)))) :
    (P.map (bar (plane (form Q 3)))).map (conjAutOrth (Q := Q) g).toMonoidHom =
      (P.map (omegaConj (Q := Q) g)).map (bar (plane (form Q 3))) := by
  apply Subgroup.ext
  intro z
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨omegaConj (Q := Q) g p, Subgroup.mem_map_of_mem _ hp,
      (conjAutOrth_bar (Q := Q) g p).symm⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := Subgroup.mem_map.mp hq
    exact ⟨bar (plane (form Q 3)) p, Subgroup.mem_map_of_mem _ hp, conjAutOrth_bar (Q := Q) g p⟩

private theorem conjAutOrth_smul_conjClass (g : orth (plane (form Q 3))) (P : Subgroup (Omega (plane (form Q 3)))) :
    conjAutOrth (Q := Q) g • conjClass (P.map (bar (plane (form Q 3)))) =
      conjClass ((P.map (omegaConj (Q := Q) g)).map (bar (plane (form Q 3)))) := by
  rw [map_smul_conjClass]
  congr 1
  exact map_bar_conjAutOrth (Q := Q) g P

private theorem conjAutOrth_smul_x0 (ha : Q.Anisotropic) (g : orth (plane (form Q 3))) :
    conjAutOrth (Q := Q) g • x0Class Q = x0Class Q := by
  classical
  let A : SemiSim (plane (form Q 3)) := orthSemiSimHom (plane (form Q 3)) g
  have hInd : Induced (plane (form Q 3)) (conjAutOrth (Q := Q) g) := by
    refine ⟨A.f, A.σ, A.c, A.toSimilitude, fun p => ?_⟩
    exact simAutFun_bar (Q := plane (form Q 3)) A p
  have hpres := paired_preserves_of_induced (Q := Q) (d := 1) ha
    (conjAutOrth (Q := Q) g) hInd
  obtain ⟨a, haeq⟩ := hpres
  rw [map_smul_conjClass]
  apply conjClass_eq_iff.mpr
  refine ⟨a⁻¹, ?_⟩
  have h := congrArg (fun K : Subgroup (AxisGroup (form Q 3)) =>
    K.map (MulAut.conj a⁻¹).toMonoidHom) haeq
  try dsimp only at h
  have hcancel := map_conj_inv_cancel
    ((pointGroup (form Q 3) (twoPairs_form Q 1)).map
      (conjAutOrth (Q := Q) g).toMonoidHom) a
  rw [hcancel] at h
  exact h


theorem orbit_not_two_of_separated
    (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0)
    {W0 W1 : Submodule K (PlaneSpace K (Space K E 3))}
    (hW0tot : ∀ x ∈ W0, plane (form Q 3) x = 0) (hW0d : Module.finrank K W0 = 4)
    (hW1tot : ∀ x ∈ W1, plane (form Q 3) x = 0) (hW1d : Module.finrank K W1 = 4)
    (hsep : W1 ∉ orbitSet (plane (form Q 3)) W0)
    (hcard : (MulAction.orbit (MulAut (AxisGroup (form Q 3))) (x0Class Q)).ncard = 2) :
    False := by
  classical
  let G := MulAut (AxisGroup (form Q 3))
  let x0 := x0Class Q
  let O := MulAction.orbit G x0
  obtain ⟨a, b, hab, hOab⟩ := Set.ncard_eq_two.mp hcard
  have hx0pair : x0 ∈ ({a, b} : Set (Set (Subgroup (AxisGroup (form Q 3))))) := by
    rw [← hOab]
    exact ⟨1, one_smul G x0⟩
  have hmemab : x0 = a ∨ x0 = b := by simpa using hx0pair
  let y : Set (Subgroup (AxisGroup (form Q 3))) := if a = x0 then b else a
  have hyne : y ≠ x0 := by
    dsimp only [y]
    split_ifs with hax
    · intro hy
      apply hab
      exact hax.trans hy.symm
    · exact hax
  have hy_mem : y ∈ O := by
    have hyab : y ∈ ({a, b} : Set (Set (Subgroup (AxisGroup (form Q 3))))) := by
      dsimp only [y]
      split_ifs with hax
      · simp
      · simp
    rw [← hOab] at hyab
    exact hyab
  have hOsub : ∀ z ∈ O, z = x0 ∨ z = y := by
    intro z hz
    have hzab : z = a ∨ z = b := by
      rw [show O = {a, b} from hOab] at hz
      simpa using hz
    dsimp only [y]
    split_ifs with hax
    · rcases hzab with rfl | rfl
      · exact Or.inl hax
      · exact Or.inr rfl
    · have hxb : x0 = b := by
        rcases hmemab with h | h
        · exact absurd h.symm hax
        · exact h
      rcases hzab with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl hxb.symm
  have hy_data := (orbit_plane_subset (Q := Q) ha hfin y hy_mem).resolve_left hyne
  obtain ⟨P, W, hPp, h4, hWtot, hWfix, hPfix, hyeq⟩ := hy_data
  have hout : ∃ W' : Submodule K (PlaneSpace K (Space K E 3)),
      (∀ x ∈ W', plane (form Q 3) x = 0) ∧ Module.finrank K W' = 4 ∧
        W' ∉ orbitSet (plane (form Q 3)) W := by
    by_cases h0 : W0 ∈ orbitSet (plane (form Q 3)) W
    · by_cases h1 : W1 ∈ orbitSet (plane (form Q 3)) W
      · exfalso
        exact hsep (orbitSet_trans (plane (form Q 3))
          (orbitSet_symm (plane (form Q 3)) h0) h1)
      · exact ⟨W1, hW1tot, hW1d, h1⟩
    · exact ⟨W0, hW0tot, hW0d, h0⟩
  obtain ⟨W', hW'tot, hW'd, hW'not⟩ := hout
  obtain ⟨g, hg⟩ := plane_orth_transitive (Q := Q) hfin hWtot hW'tot h4 hW'd
  let F := conjAutOrth (Q := Q) g
  let P' := P.map (omegaConj (Q := Q) g)
  have hF_fix_x0 : F • x0 = x0 := conjAutOrth_smul_x0 (Q := Q) ha g
  have hFy_mem : F • y ∈ O := by
    obtain ⟨h, hh⟩ := hy_mem
    refine ⟨F * h, ?_⟩
    change (F * h) • x0 = F • y
    have hh' : h • x0 = y := hh
    rw [SemigroupAction.mul_smul, hh']
  have hFy_ne : F • y ≠ x0 := by
    intro heq
    have hFinv : F⁻¹ • x0 = x0 := by
      have h1 : x0 = F⁻¹ • x0 := by
        have h2 := congrArg (fun z => F⁻¹ • z) hF_fix_x0
        simpa [SemigroupAction.mul_smul] using h2
      exact h1.symm
    have hyx : y = x0 := by
      have h1 : y = F⁻¹ • x0 := by
        have h2 := congrArg (fun z => F⁻¹ • z) heq
        simpa [SemigroupAction.mul_smul] using h2
      rw [hFinv] at h1
      exact h1
    exact hyne hyx
  have hF_fix_y : F • y = y := by
    rcases hOsub (F • y) hFy_mem with h | h
    · exact absurd h hFy_ne
    · exact h
  have hFy_class : F • y = conjClass (P'.map (bar (plane (form Q 3)))) := by
    rw [hyeq]
    exact conjAutOrth_smul_conjClass (Q := Q) g P
  have hcc : conjClass (P'.map (bar (plane (form Q 3)))) =
      conjClass (P.map (bar (plane (form Q 3)))) := by
    have h1 : conjClass (P'.map (bar (plane (form Q 3)))) = y :=
      hFy_class.symm.trans hF_fix_y
    exact h1.trans hyeq
  have hP'p : IsPGroup (ringChar K) P' := isPGroup_map_omegaConj (Q := Q) hPp g
  have hP'fix : P'.map (Omega (plane (form Q 3))).subtype =
      pointwiseStabilizer (plane (form Q 3)) W' := by
    dsimp only [P']
    rw [map_omegaConj_subtype_eq]
    rw [hPfix]
    rw [pointwiseStabilizer_map_conj]
    rw [hg]
  have hW'fix : ∀ v, v ∈ W' ↔
      v ∈ fixedSpace (plane (form Q 3)) P' ∧ plane (form Q 3) v = 0 := by
    intro v
    constructor
    · intro hv
      rw [← hg] at hv
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
      obtain ⟨huP, huq⟩ := (hWfix u).mp hu
      constructor
      · dsimp only [P']
        rw [fixedSpace_omegaConj]
        exact Submodule.mem_map_of_mem huP
      · change plane (form Q 3) (g.val u) = 0
        rw [g.property u]
        exact huq
    · rintro ⟨hvP', hvq⟩
      have hvmap : v ∈ (fixedSpace (plane (form Q 3)) P).map
          (g.val : PlaneSpace K (Space K E 3) →ₗ[K] PlaneSpace K (Space K E 3)) := by
        dsimp only [P'] at hvP'
        rw [fixedSpace_omegaConj] at hvP'
        exact hvP'
      obtain ⟨u, huP, rfl⟩ := Submodule.mem_map.mp hvmap
      have huq : plane (form Q 3) u = 0 := by
        have hqg : plane (form Q 3) (g.val u) = plane (form Q 3) u := g.property u
        rw [← hqg]
        exact hvq
      have huW : u ∈ W := (hWfix u).mpr ⟨huP, huq⟩
      rw [← hg]
      exact Submodule.mem_map_of_mem huW
  have hconj : ∃ a : AxisGroup (form Q 3),
      (P.map (bar (plane (form Q 3)))).map (MulAut.conj a).toMonoidHom =
        P'.map (bar (plane (form Q 3))) := by
    have hmem : P'.map (bar (plane (form Q 3))) ∈
        conjClass (P.map (bar (plane (form Q 3)))) :=
      conjClass_eq_iff.mp hcc
    obtain ⟨a, ha⟩ := hmem
    exact ⟨a, ha.symm⟩
  exact hW'not ((pointwiseStabilizer_orbit_iff (Q := Q) P P' hPp hP'p hPfix hP'fix
    hWfix hW'fix).mp hconj)

/-- In characteristic two the index of the similitudes image in the outer
automorphism group in the split eight-dimensional case divides three. -/
theorem simOuter_index_dvd_three_of_char_two
    (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0) (h2zero : (2 : K) = 0) :
    (simOuter Q 4).index ∣ 3 := by
  classical
  let x0 := x0Class Q
  let O := MulAction.orbit (MulAut (AxisGroup (form Q 3))) x0
  have hidxeq : (simOuter Q 4).index = O.ncard :=
    simOuter_index_eq_orbit_plane_ncard (Q := Q) ha
  have hle : O.ncard ≤ 3 := orbit_ncard_le_three_of_char_two (Q := Q) ha hfin h2zero
  obtain ⟨W0, W1, hW0tot, hW0d, hW1tot, hW1d, hsep⟩ :=
    exists_separated_plane_char_two (Q := Q) ha hfin h2zero
  have hne : O.ncard ≠ 2 := by
    intro hcard
    exact orbit_not_two_of_separated (Q := Q) ha hfin hW0tot hW0d hW1tot hW1d hsep hcard
  have hmemO : x0 ∈ O := ⟨1, one_smul _ x0⟩
  have hpos : 0 < O.ncard := by
    haveI : Nonempty { z : Set (Subgroup (AxisGroup (form Q 3))) // z ∈ O } :=
      ⟨⟨x0, hmemO⟩⟩
    have h := Nat.card_pos (α := { z : Set (Subgroup (AxisGroup (form Q 3))) // z ∈ O })
    rwa [Nat.card_coe_set_eq] at h
  have hcases : O.ncard = 1 ∨ O.ncard = 3 := by omega
  rw [hidxeq]
  rcases hcases with h | h <;> rw [h] <;> norm_num

end NonTwo

#print axioms orbitSet_symm
#print axioms orbitSet_trans
#print axioms plane_orbit_cover
#print axioms orbit_ncard_le_three_of_char_two
#print axioms simOuter_index_dvd_three_of_char_two

end
end HS.AlmostSimple.Quadratic
