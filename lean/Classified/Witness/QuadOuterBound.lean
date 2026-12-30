module

public import Witness.QuadOuter
public import Witness.QuadOuterIndex

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

/-- Squaring on the unit group. -/
def squareHom (K : Type) [Field K] : Kˣ →* Kˣ where
  toFun u := Units.mk0 ((u : K) ^ 2) (pow_ne_zero 2 (Units.ne_zero u))
  map_one' := by
    apply Units.ext
    change ((1 : K) ^ 2) = 1
    ring
  map_mul' a b := by
    apply Units.ext
    change (((a : K) * (b : K)) ^ 2) = (a : K) ^ 2 * (b : K) ^ 2
    ring

/-- The subgroup of squares in the unit group. -/
def squaresSub (K : Type) [Field K] : Subgroup Kˣ := (squareHom K).range

theorem squareHom_ker_card_le_two (K : Type) [Field K] [Finite K] :
    Nat.card (squareHom K).ker ≤ 2 := by
  classical
  let e : (squareHom K).ker → Fin 2 := fun x =>
    if (x : Kˣ) = 1 then 0 else 1
  have hmem : ∀ x : (squareHom K).ker, ((x : Kˣ) : K) = 1 ∨ ((x : Kˣ) : K) = -1 := by
    intro x
    have hx := x.property
    rw [MonoidHom.mem_ker] at hx
    have hval : ((x : Kˣ) : K) ^ 2 = 1 := by
      have h := congrArg Units.val hx
      simpa [squareHom] using h
    exact sq_eq_one_iff.mp hval
  have hinj : Function.Injective e := by
    intro x y hxy
    have hx := hmem x
    have hy := hmem y
    by_cases hx1 : (x : Kˣ) = 1
    · have hx0 : e x = 0 := by
        change (if (x : Kˣ) = 1 then (0 : Fin 2) else 1) = 0
        rw [if_pos hx1]
      have hy1 : (y : Kˣ) = 1 := by
        by_contra hyne
        have hy1v : e y = 1 := by
          change (if (y : Kˣ) = 1 then (0 : Fin 2) else 1) = 1
          rw [if_neg hyne]
        rw [hx0, hy1v] at hxy
        exact absurd hxy (by decide)
      exact Subtype.ext (hx1.trans hy1.symm)
    · have hx1v : e x = 1 := by
        change (if (x : Kˣ) = 1 then (0 : Fin 2) else 1) = 1
        rw [if_neg hx1]
      have hy1 : (y : Kˣ) ≠ 1 := by
        intro hy1
        have hy0 : e y = 0 := by
          change (if (y : Kˣ) = 1 then (0 : Fin 2) else 1) = 0
          rw [if_pos hy1]
        rw [hx1v, hy0] at hxy
        exact absurd hxy (by decide)
      have hxk : ((x : Kˣ) : K) = -1 := by
        rcases hx with h | h
        · exact absurd (Units.ext h) hx1
        · exact h
      have hyk : ((y : Kˣ) : K) = -1 := by
        rcases hy with h | h
        · exact absurd (Units.ext h) hy1
        · exact h
      exact Subtype.ext (Units.ext (hxk.trans hyk.symm))
  have hle := Nat.card_le_card_of_injective e hinj
  simpa using hle

theorem squaresSub_index_le_two (K : Type) [Field K] [Finite K] :
    (squaresSub K).index ≤ 2 := by
  have hK := Subgroup.index_ker (squareHom K)
  have h1 := (squareHom K).ker.index_mul_card
  have h2 := (squareHom K).range.index_mul_card
  have hpos : 0 < Nat.card (squareHom K).range := Nat.card_pos
  have heq : Nat.card (squareHom K).range * (squareHom K).range.index =
      Nat.card (squareHom K).range * Nat.card (squareHom K).ker := by
    rw [mul_comm, h2]
    rw [← hK, h1]
  have hcard : (squareHom K).range.index = Nat.card (squareHom K).ker :=
    Nat.eq_of_mul_eq_mul_left hpos heq
  rw [squaresSub, hcard]
  exact squareHom_ker_card_le_two K

theorem squaresSub_index_eq_one_of_card_two (K : Type) [Field K] [Finite K]
    (hK : Nat.card K = 2) : (squaresSub K).index = 1 := by
  have hcard := Subgroup.index_mul_card (squaresSub K)
  have hun : Nat.card Kˣ = Nat.card K - 1 := Nat.card_units K
  rw [hK] at hun
  have hpos : 0 < Nat.card (squaresSub K) := Nat.card_pos
  have hle : (squaresSub K).index ≤ 1 := by
    calc (squaresSub K).index = (squaresSub K).index * 1 := (mul_one _).symm
      _ ≤ (squaresSub K).index * Nat.card (squaresSub K) := Nat.mul_le_mul_left _ hpos
      _ = 1 := by rw [hcard, hun]
  have hposi : 0 < (squaresSub K).index := by
    have hdvd : (squaresSub K).index ∣ Nat.card Kˣ :=
      ⟨Nat.card (squaresSub K), hcard.symm⟩
    rw [hun] at hdvd
    exact Nat.pos_of_dvd_of_pos hdvd (by decide)
  omega

/-- Squaring is surjective on a finite field of characteristic two, so the
square-class subgroup is the whole unit group. -/
theorem squaresSub_index_eq_one_of_char_two (K : Type) [Field K] [Finite K]
    (h2 : (2 : K) = 0) : (squaresSub K).index = 1 := by
  have hneg : ∀ y : K, -y = y := by
    intro y
    rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
  have hsq : Function.Surjective (fun x : K => x ^ 2) := by
    apply Finite.surjective_of_injective
    intro x y hxy
    change x ^ 2 = y ^ 2 at hxy
    have hsub : (x - y) * (x + y) = 0 := by
      calc (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
        _ = 0 := by rw [hxy, sub_self]
    rcases mul_eq_zero.mp hsub with h | h
    · exact sub_eq_zero.mp h
    · have hsum : x + y = x - y := by rw [sub_eq_add_neg, hneg]
      exact sub_eq_zero.mp (hsum ▸ h)
  have htop : squaresSub K = ⊤ := by
    apply eq_top_iff.mpr
    intro u _
    obtain ⟨x, hx⟩ := hsq (u : K)
    change x ^ 2 = (u : K) at hx
    have hx0 : x ≠ 0 := by
      intro h0
      apply Units.ne_zero u
      rw [← hx, h0]
      norm_num
    refine ⟨Units.mk0 x hx0, ?_⟩
    apply Units.ext
    change x ^ 2 = (u : K)
    exact hx
  rw [htop]
  exact Subgroup.index_eq_one.mpr rfl


/-- In odd characteristic the square-class kernel has exactly the two elements
`1` and `-1`. -/
theorem squareHom_ker_card_eq_two_of_odd (K : Type) [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) : Nat.card (squareHom K).ker = 2 := by
  have hle := squareHom_ker_card_le_two K
  have hne : (1 : K) ≠ -1 := by
    intro h
    apply h2
    calc (2 : K) = (1 : K) + 1 := by norm_num
      _ = (-1 : K) + 1 := by nth_rewrite 1 [h]; rfl
      _ = 0 := neg_add_cancel 1
  have hu1 : (1 : Kˣ) ∈ (squareHom K).ker := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    change (((1 : Kˣ) : K) ^ 2) = ((1 : Kˣ) : K)
    simp
  have hum : (-1 : Kˣ) ∈ (squareHom K).ker := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    change (((-1 : Kˣ) : K) ^ 2) = ((1 : Kˣ) : K)
    rw [Units.val_neg, Units.val_one]
    ring
  let f : Fin 2 → (squareHom K).ker := fun i =>
    if i = 0 then ⟨1, hu1⟩ else ⟨-1, hum⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hv : (((f i : (squareHom K).ker) : Kˣ) : K) = (((f j : (squareHom K).ker) : Kˣ) : K) :=
      congrArg (fun z : (squareHom K).ker => ((z : Kˣ) : K)) hij
    fin_cases i <;> fin_cases j <;> simp [f, Units.val_neg] at hv ⊢
    · exact hne hv
    · exact hne hv.symm
  have hge : 2 ≤ Nat.card (squareHom K).ker := by
    have h := Nat.card_le_card_of_injective f hinj
    simpa using h
  omega

/-- In odd characteristic the square-class subgroup has index two. -/
theorem squaresSub_index_eq_two_of_odd (K : Type) [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) : (squaresSub K).index = 2 := by
  have hcard : (squaresSub K).index = Nat.card (squareHom K).ker := by
    have hK := Subgroup.index_ker (squareHom K)
    have h1 := (squareHom K).ker.index_mul_card
    have h2' := (squareHom K).range.index_mul_card
    have hpos : 0 < Nat.card (squareHom K).range := Nat.card_pos
    have heq : Nat.card (squareHom K).range * (squareHom K).range.index =
        Nat.card (squareHom K).range * Nat.card (squareHom K).ker := by
      rw [mul_comm, h2']
      rw [← hK, h1]
    have hrange : (squareHom K).range.index = Nat.card (squareHom K).ker :=
      Nat.eq_of_mul_eq_mul_left hpos heq
    simpa [squaresSub] using hrange
  rw [hcard, squareHom_ker_card_eq_two_of_odd K h2]

/-- In odd characteristic a finite field has exactly twice as many nonzero
elements as squares. -/
theorem squares_card_eq_of_odd (K : Type) [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) :
    Nat.card K - 1 = 2 * Nat.card (squaresSub K) := by
  have hcard := Subgroup.index_mul_card (squaresSub K)
  have hun : Nat.card Kˣ = Nat.card K - 1 := Nat.card_units K
  rw [hun, squaresSub_index_eq_two_of_odd K h2] at hcard
  exact hcard.symm


section OuterIndexBound

instance semiSim_finite (Q : QuadraticForm K E) [Finite K] [Finite E] : Finite (SemiSim Q) := by
  haveI : Finite (E → E) := Pi.finite
  haveI : Finite (K → K) := Pi.finite
  refine Finite.of_injective (fun A : SemiSim Q =>
    ((A.f : E → E), (A.σ : K → K), A.c)) ?_
  intro A B h
  have h1 : (A.f : E → E) = (B.f : E → E) := congrArg Prod.fst h
  have h2 : (A.σ : K → K) = (B.σ : K → K) := congrArg (fun p => p.2.1) h
  have h3 : A.c = B.c := congrArg (fun p => p.2.2) h
  have hf : A.f = B.f := AddEquiv.ext (fun x => congrFun h1 x)
  have hσ : A.σ = B.σ := RingEquiv.ext (fun x => congrFun h2 x)
  exact SemiSim.ext hf hσ h3

theorem orthSemiSimHom_injective (Q : QuadraticForm K E) :
    Function.Injective (orthSemiSimHom Q) := by
  intro g h e
  exact Subtype.ext (LinearEquiv.ext fun x =>
    congrArg (fun A : SemiSim Q => A.f x) e)

theorem omegaSub_eq_map (Q : QuadraticForm K E) :
    omegaSub Q = (Omega Q).map (orthSemiSimHom Q) := by
  ext A
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.val, g.property, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩

theorem omegaSub_le_isomSub (Q : QuadraticForm K E) :
    omegaSub Q ≤ (orthSemiSimHom Q).range := by
  intro A hA
  rw [omegaSub_eq_map] at hA
  obtain ⟨g, _, rfl⟩ := hA
  exact ⟨g, rfl⟩

theorem isomSub_relIndex (Q : QuadraticForm K E) :
    (omegaSub Q).relIndex (orthSemiSimHom Q).range = (Omega Q).index := by
  have hmap := (Omega Q).map (MonoidHom.ofInjective (orthSemiSimHom_injective Q) :
      orth Q →* (orthSemiSimHom Q).range)
  have hmap' : (Omega Q).map (MonoidHom.ofInjective (orthSemiSimHom_injective Q) :
      orth Q →* (orthSemiSimHom Q).range) =
      (omegaSub Q).subgroupOf (orthSemiSimHom Q).range := by
    ext A
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨g, hg, hfg⟩
      rw [omegaSub_eq_map]
      exact ⟨g, hg, congrArg Subtype.val hfg⟩
    · intro hA
      rw [omegaSub_eq_map] at hA
      obtain ⟨g, hg, hgA⟩ := hA
      exact ⟨g, hg, Subtype.ext hgA⟩
  show ((omegaSub Q).subgroupOf (orthSemiSimHom Q).range).index = (Omega Q).index
  rw [← hmap']
  exact Subgroup.index_map_equiv (Omega Q)
    (MonoidHom.ofInjective (orthSemiSimHom_injective Q))

theorem isomSub_le_lin (Q : QuadraticForm K E) :
    (orthSemiSimHom Q).range ≤ (sigmaHom Q).ker := by
  rintro A ⟨g, rfl⟩
  rw [MonoidHom.mem_ker]
  change (orthSemiSim g).σ = 1
  rfl

theorem scalars_le_lin (Q : QuadraticForm K E) :
    scalarsSub Q ≤ (sigmaHom Q).ker := by
  rintro A ⟨u, rfl⟩
  rw [MonoidHom.mem_ker]
  change (scalarSim Q u).σ = 1
  rfl

theorem isomSub_commute_scalars (Q : QuadraticForm K E) {t z : SemiSim Q}
    (ht : t ∈ (orthSemiSimHom Q).range) (hz : z ∈ scalarsSub Q) :
    t * z = z * t := by
  obtain ⟨g, rfl⟩ := ht
  obtain ⟨u, rfl⟩ := hz
  apply SemiSim.ext
  · apply AddEquiv.ext
    intro x
    change g.val ((u : K) • x) = (u : K) • g.val x
    rw [map_smul]
  · apply RingEquiv.ext
    intro k
    rfl
  · change (1 : K) * RingEquiv.refl K ((u : K) ^ 2) =
      (u : K) ^ 2 * RingEquiv.refl K 1
    simp

def scalarKer (Q : QuadraticForm K E) (u : Kˣ) : (sigmaHom Q).ker :=
  ⟨scalarSim Q u, by
    rw [MonoidHom.mem_ker]
    change (scalarSim Q u).σ = 1
    rfl⟩

theorem linMul_scalarKer (Q : QuadraticForm K E) (u : Kˣ) :
    linMulHom Q (scalarKer Q u) = squareHom K u := by
  apply Units.ext
  change (scalarSim Q u).c = ((u : K) ^ 2)
  rfl

theorem linMul_eq_one_of_isom (Q : QuadraticForm K E) {t : SemiSim Q}
    (ht : t ∈ (orthSemiSimHom Q).range) (h : t ∈ (sigmaHom Q).ker) :
    linMulHom Q ⟨t, h⟩ = 1 := by
  obtain ⟨g, rfl⟩ := ht
  apply Units.ext
  change (orthSemiSim g).c = 1
  rfl

instance squaresSub_normal (K : Type) [Field K] : (squaresSub K).Normal :=
  ⟨fun n hn g => by
    have h : g * n * g⁻¹ = n := by
      rw [mul_comm g n, mul_assoc, mul_inv_cancel, mul_one]
    rw [h]
    exact hn⟩

def shiftHom (Q : QuadraticForm K E) : (sigmaHom Q).ker →* Kˣ ⧸ squaresSub K :=
  (QuotientGroup.mk' (squaresSub K)).comp (linMulHom Q)

theorem mem_sup_of_commute {G : Type} [Group G] {T Z : Subgroup G}
    (hc : ∀ t ∈ T, ∀ z ∈ Z, t * z = z * t) {x : G} :
    x ∈ T ⊔ Z ↔ ∃ t ∈ T, ∃ z ∈ Z, x = t * z := by
  constructor
  · intro hx
    let S : Subgroup G :=
      { carrier := {x : G | ∃ t ∈ T, ∃ z ∈ Z, x = t * z}
        one_mem' := ⟨1, T.one_mem, 1, Z.one_mem, by simp⟩
        mul_mem' := by
          rintro x y ⟨t, ht, z, hz, rfl⟩ ⟨t', ht', z', hz', rfl⟩
          refine ⟨t * t', T.mul_mem ht ht', z * z', Z.mul_mem hz hz', ?_⟩
          calc t * z * (t' * z') = t * (z * t') * z' := by group
            _ = t * (t' * z) * z' := by rw [hc t' ht' z hz]
            _ = t * t' * (z * z') := by group
        inv_mem' := by
          rintro x ⟨t, ht, z, hz, rfl⟩
          refine ⟨t⁻¹, T.inv_mem ht, z⁻¹, Z.inv_mem hz, ?_⟩
          rw [_root_.mul_inv_rev]
          exact (hc t⁻¹ (T.inv_mem ht) z⁻¹ (Z.inv_mem hz)).symm }
    have hle : T ⊔ Z ≤ S := sup_le
      (fun t ht => ⟨t, ht, 1, Z.one_mem, (mul_one t).symm⟩)
      (fun z hz => ⟨1, T.one_mem, z, hz, (one_mul z).symm⟩)
    exact hle hx
  · rintro ⟨t, ht, z, hz, rfl⟩
    exact Subgroup.mul_mem_sup ht hz

theorem ker_shiftHom (Q : QuadraticForm K E) :
    (shiftHom Q).ker =
      ((orthSemiSimHom Q).range ⊔ scalarsSub Q).subgroupOf (sigmaHom Q).ker := by
  ext A
  constructor
  · intro hA
    rw [MonoidHom.mem_ker] at hA
    have h1 : (linMulHom Q A : Kˣ ⧸ squaresSub K) = 1 := by
      simpa [shiftHom] using hA
    have hmem : linMulHom Q A ∈ squaresSub K :=
      (QuotientGroup.eq_one_iff (linMulHom Q A)).mp h1
    obtain ⟨u, hu⟩ := hmem
    have hlin : linMulHom Q (A * (scalarKer Q u)⁻¹) = 1 := by
      rw [map_mul, map_inv, linMul_scalarKer, hu, mul_inv_cancel]
    have hmemker : A * (scalarKer Q u)⁻¹ ∈ (linMulHom Q).ker := by
      rw [MonoidHom.mem_ker]
      exact hlin
    rw [← range_orthToKer] at hmemker
    obtain ⟨g, hg⟩ := hmemker
    have heq : A.val = orthSemiSim g * scalarSim Q u := by
      have hval := congrArg Subtype.val hg
      change orthSemiSim g = A.val * (scalarSim Q u)⁻¹ at hval
      rw [hval]
      group
    rw [Subgroup.mem_subgroupOf]
    show A.val ∈ (orthSemiSimHom Q).range ⊔ scalarsSub Q
    rw [heq]
    exact Subgroup.mul_mem_sup ⟨g, rfl⟩ ⟨u, rfl⟩
  · intro hA
    rw [Subgroup.mem_subgroupOf] at hA
    rw [MonoidHom.mem_ker]
    obtain ⟨t, ht, z, hz, hAz⟩ :=
      (mem_sup_of_commute (fun t ht z hz => isomSub_commute_scalars Q ht hz)).mp hA
    have htker : t ∈ (sigmaHom Q).ker := isomSub_le_lin Q ht
    have hzker : z ∈ (sigmaHom Q).ker := scalars_le_lin Q hz
    let tA : (sigmaHom Q).ker := ⟨t, htker⟩
    let zA : (sigmaHom Q).ker := ⟨z, hzker⟩
    have hAeq : A = tA * zA := Subtype.ext hAz
    have ht1 : shiftHom Q tA = 1 := by
      change (QuotientGroup.mk' (squaresSub K)) (linMulHom Q tA) = 1
      rw [linMul_eq_one_of_isom Q ht htker, map_one]
    have hz1 : shiftHom Q zA = 1 := by
      obtain ⟨u, rfl⟩ := hz
      have hh : zA = scalarKer Q u := Subtype.ext rfl
      rw [hh]
      change (QuotientGroup.mk' (squaresSub K)) (linMulHom Q (scalarKer Q u)) = 1
      rw [linMul_scalarKer, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨u, rfl⟩
    rw [hAeq, map_mul, ht1, hz1, mul_one]

variable [Finite K]

instance ringAut_finite (K : Type) [Field K] [Finite K] : Finite (RingAut K) :=
  Finite.of_injective (fun e : RingAut K => (e : K → K))
    (fun _ _ h => RingEquiv.ext fun x => congrFun h x)

theorem index_isom_scalars_le (Q : QuadraticForm K E) :
    ((orthSemiSimHom Q).range ⊔ scalarsSub Q).index ≤ Nat.card (RingAut K) * 2 := by
  have hle : (orthSemiSimHom Q).range ⊔ scalarsSub Q ≤ (sigmaHom Q).ker :=
    sup_le (isomSub_le_lin Q) (scalars_le_lin Q)
  have hmul := Subgroup.relIndex_mul_index hle
  rw [← hmul]
  have hrel : ((orthSemiSimHom Q).range ⊔ scalarsSub Q).relIndex (sigmaHom Q).ker ≤ 2 := by
    have hk := ker_shiftHom Q
    calc ((orthSemiSimHom Q).range ⊔ scalarsSub Q).relIndex (sigmaHom Q).ker
        = (shiftHom Q).ker.index := by
          show (((orthSemiSimHom Q).range ⊔ scalarsSub Q).subgroupOf (sigmaHom Q).ker).index = _
          rw [← hk]
      _ = Nat.card (shiftHom Q).range := Subgroup.index_ker _
      _ ≤ Nat.card (Kˣ ⧸ squaresSub K) :=
          Nat.card_le_card_of_injective
            (fun x : (shiftHom Q).range => (x : Kˣ ⧸ squaresSub K)) Subtype.val_injective
      _ = (squaresSub K).index := (Subgroup.index_eq_card (squaresSub K)).symm
      _ ≤ 2 := squaresSub_index_le_two K
  have hker : (sigmaHom Q).ker.index = Nat.card (sigmaHom Q).range := Subgroup.index_ker _
  have hrange : Nat.card (sigmaHom Q).range ≤ Nat.card (RingAut K) :=
    Nat.card_le_card_of_injective
      (fun x : (sigmaHom Q).range => (x : RingAut K)) Subtype.val_injective
  calc ((orthSemiSimHom Q).range ⊔ scalarsSub Q).relIndex (sigmaHom Q).ker *
        (sigmaHom Q).ker.index
      ≤ 2 * Nat.card (RingAut K) := Nat.mul_le_mul hrel (by rw [hker]; exact hrange)
    _ = Nat.card (RingAut K) * 2 := mul_comm _ _

theorem index_isom_scalars_le_of_card_two (Q : QuadraticForm K E)
    (hK : Nat.card K = 2) :
    ((orthSemiSimHom Q).range ⊔ scalarsSub Q).index ≤ Nat.card (RingAut K) := by
  have hle : (orthSemiSimHom Q).range ⊔ scalarsSub Q ≤ (sigmaHom Q).ker :=
    sup_le (isomSub_le_lin Q) (scalars_le_lin Q)
  have hmul := Subgroup.relIndex_mul_index hle
  rw [← hmul]
  have hrel : ((orthSemiSimHom Q).range ⊔ scalarsSub Q).relIndex (sigmaHom Q).ker ≤ 1 := by
    have hk := ker_shiftHom Q
    calc ((orthSemiSimHom Q).range ⊔ scalarsSub Q).relIndex (sigmaHom Q).ker
        = (shiftHom Q).ker.index := by
          show (((orthSemiSimHom Q).range ⊔ scalarsSub Q).subgroupOf (sigmaHom Q).ker).index = _
          rw [← hk]
      _ = Nat.card (shiftHom Q).range := Subgroup.index_ker _
      _ ≤ Nat.card (Kˣ ⧸ squaresSub K) :=
          Nat.card_le_card_of_injective
            (fun x : (shiftHom Q).range => (x : Kˣ ⧸ squaresSub K)) Subtype.val_injective
      _ = (squaresSub K).index := (Subgroup.index_eq_card (squaresSub K)).symm
      _ = 1 := squaresSub_index_eq_one_of_card_two K hK
  have hker : (sigmaHom Q).ker.index = Nat.card (sigmaHom Q).range := Subgroup.index_ker _
  have hrange : Nat.card (sigmaHom Q).range ≤ Nat.card (RingAut K) :=
    Nat.card_le_card_of_injective
      (fun x : (sigmaHom Q).range => (x : RingAut K)) Subtype.val_injective
  calc ((orthSemiSimHom Q).range ⊔ scalarsSub Q).relIndex (sigmaHom Q).ker *
        (sigmaHom Q).ker.index
      ≤ 1 * Nat.card (RingAut K) := Nat.mul_le_mul hrel (by rw [hker]; exact hrange)
    _ = Nat.card (RingAut K) := one_mul _

/-- In odd characteristic the square-class subgroup has index exactly two, so
the index of the scalar-extended isometry subgroup divides twice the number
of field automorphisms. -/
theorem index_isom_scalars_dvd_of_odd (Q : QuadraticForm K E)
    (h2 : (2 : K) ≠ 0) :
    ((orthSemiSimHom Q).range ⊔ scalarsSub Q).index ∣ 2 * Nat.card (RingAut K) := by
  have hle : (orthSemiSimHom Q).range ⊔ scalarsSub Q ≤ (sigmaHom Q).ker :=
    sup_le (isomSub_le_lin Q) (scalars_le_lin Q)
  rw [← Subgroup.relIndex_mul_index hle]
  apply Nat.mul_dvd_mul
  · have hrel : ((orthSemiSimHom Q).range ⊔ scalarsSub Q).relIndex (sigmaHom Q).ker
        = (shiftHom Q).ker.index := by
      show (((orthSemiSimHom Q).range ⊔ scalarsSub Q).subgroupOf (sigmaHom Q).ker).index = _
      rw [← ker_shiftHom Q]
    rw [hrel, Subgroup.index_ker]
    have h1 : Nat.card (shiftHom Q).range ∣ Nat.card (Kˣ ⧸ squaresSub K) :=
      Subgroup.card_subgroup_dvd_card (shiftHom Q).range
    have h2 : Nat.card (Kˣ ⧸ squaresSub K) = 2 :=
      (Subgroup.index_eq_card (squaresSub K)).symm.trans
        (squaresSub_index_eq_two_of_odd K h2)
    rwa [h2] at h1
  · rw [Subgroup.index_ker]
    exact Subgroup.card_subgroup_dvd_card (sigmaHom Q).range

theorem index_isom_scalars_le_of_char_two (Q : QuadraticForm K E)
    (h2 : (2 : K) = 0) :
    ((orthSemiSimHom Q).range ⊔ scalarsSub Q).index ≤ Nat.card (RingAut K) := by
  have hle : (orthSemiSimHom Q).range ⊔ scalarsSub Q ≤ (sigmaHom Q).ker :=
    sup_le (isomSub_le_lin Q) (scalars_le_lin Q)
  have hmul := Subgroup.relIndex_mul_index hle
  rw [← hmul]
  have hrel : ((orthSemiSimHom Q).range ⊔ scalarsSub Q).relIndex (sigmaHom Q).ker ≤ 1 := by
    have hk := ker_shiftHom Q
    calc ((orthSemiSimHom Q).range ⊔ scalarsSub Q).relIndex (sigmaHom Q).ker
        = (shiftHom Q).ker.index := by
          show (((orthSemiSimHom Q).range ⊔ scalarsSub Q).subgroupOf (sigmaHom Q).ker).index = _
          rw [← hk]
      _ = Nat.card (shiftHom Q).range := Subgroup.index_ker _
      _ ≤ Nat.card (Kˣ ⧸ squaresSub K) :=
          Nat.card_le_card_of_injective
            (fun x : (shiftHom Q).range => (x : Kˣ ⧸ squaresSub K)) Subtype.val_injective
      _ = (squaresSub K).index := (Subgroup.index_eq_card (squaresSub K)).symm
      _ = 1 := squaresSub_index_eq_one_of_char_two K h2
  have hker : (sigmaHom Q).ker.index = Nat.card (sigmaHom Q).range := Subgroup.index_ker _
  have hrange : Nat.card (sigmaHom Q).range ≤ Nat.card (RingAut K) :=
    Nat.card_le_card_of_injective
      (fun x : (sigmaHom Q).range => (x : RingAut K)) Subtype.val_injective
  calc ((orthSemiSimHom Q).range ⊔ scalarsSub Q).relIndex (sigmaHom Q).ker *
        (sigmaHom Q).ker.index
      ≤ 1 * Nat.card (RingAut K) := Nat.mul_le_mul hrel (by rw [hker]; exact hrange)
    _ = Nat.card (RingAut K) := one_mul _

theorem ringAut_card_le_one_of_card_two (K : Type) [Field K] [Finite K]
    (hK : Nat.card K = 2) : Nat.card (RingAut K) ≤ 1 := by
  haveI : Subsingleton (RingAut K) := by
    constructor
    intro e f
    apply RingEquiv.ext
    intro x
    have hx : x = 0 ∨ x = 1 := by
      by_cases h0 : x = 0
      · exact Or.inl h0
      · exact Or.inr (eq_one_of_ne_zero' hK h0)
    rcases hx with rfl | rfl
    · simp
    · simp
  exact Finite.card_le_one_iff_subsingleton.mpr inferInstance

omit [Finite K] in
/-- The relative index of `W ⊔ Z` in `T ⊔ Z` equals its relative index in
`T` when `Z` commutes with `T`. -/
theorem relIndex_sup_eq_relIndex {G : Type} [Group G] [Finite G] (W T Z : Subgroup G)
    (hc : ∀ t ∈ T, ∀ z ∈ Z, t * z = z * t) :
    (W ⊔ Z).relIndex (T ⊔ Z) = (W ⊔ Z).relIndex T := by
  have hmemA : ∀ x : G, x ∈ T ⊔ Z ↔ ∃ t ∈ T, ∃ z ∈ Z, x = t * z :=
    fun x => mem_sup_of_commute hc
  let A : Subgroup G := T ⊔ Z
  let H : Subgroup G := W ⊔ Z
  let f : T ⧸ H.subgroupOf T → A ⧸ H.subgroupOf A :=
    fun q => Quotient.map' (fun t : T => (⟨t.val, Subgroup.mem_sup_left t.property⟩ : A))
      (by
        intro a b hab
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        exact hab) q
  have hsurj : Function.Surjective f := by
    intro q
    refine QuotientGroup.induction_on q ?_
    intro a
    rcases (hmemA a.val).mp a.property with ⟨t, ht, z, hz, hx⟩
    refine ⟨QuotientGroup.mk (⟨t, ht⟩ : T), ?_⟩
    change QuotientGroup.mk (⟨t, Subgroup.mem_sup_left ht⟩ : A) = QuotientGroup.mk a
    rw [QuotientGroup.eq]
    rw [Subgroup.mem_subgroupOf]
    change t⁻¹ * a.val ∈ H
    rw [hx]
    have h2 : t⁻¹ * (t * z) = z := by group
    rw [h2]
    exact Subgroup.mem_sup_right hz
  have hinj : Function.Injective f := by
    intro q1
    refine Quotient.inductionOn q1 ?_
    intro a q2
    refine Quotient.inductionOn q2 ?_
    intro b h
    change f (QuotientGroup.mk a) = f (QuotientGroup.mk b) at h
    change QuotientGroup.mk (⟨a.val, Subgroup.mem_sup_left a.property⟩ : A) =
      QuotientGroup.mk (⟨b.val, Subgroup.mem_sup_left b.property⟩ : A) at h
    have hh : QuotientGroup.leftRel (H.subgroupOf A)
        (⟨a.val, Subgroup.mem_sup_left a.property⟩ : A)
        (⟨b.val, Subgroup.mem_sup_left b.property⟩ : A) := Quotient.exact h
    rw [QuotientGroup.leftRel_apply] at hh
    rw [Subgroup.mem_subgroupOf] at hh
    apply Quotient.sound
    exact (QuotientGroup.leftRel_apply (s := H.subgroupOf T) (x := a) (y := b)).mpr (by
      rw [Subgroup.mem_subgroupOf]
      exact hh)
  have hcard : Nat.card (T ⧸ H.subgroupOf T) = Nat.card (A ⧸ H.subgroupOf A) :=
    Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  rw [Subgroup.relIndex, Subgroup.relIndex, Subgroup.index_eq_card, Subgroup.index_eq_card]
  exact hcard.symm

omit [Finite K] in
theorem relIndex_sup_le {G : Type} [Group G] [Finite G] (W T Z : Subgroup G)
    (hW : W ≤ T) (hc : ∀ t ∈ T, ∀ z ∈ Z, t * z = z * t) :
    (W ⊔ Z).relIndex (T ⊔ Z) ≤ W.relIndex T := by
  have hmemTZ : ∀ x : G, x ∈ T ⊔ Z ↔ ∃ t ∈ T, ∃ z ∈ Z, x = t * z :=
    fun x => mem_sup_of_commute hc
  let T' : Subgroup G := T ⊔ Z
  let W' : Subgroup G := W ⊔ Z
  have hsub : W' ≤ T' := sup_le (le_trans hW le_sup_left) le_sup_right
  show (W'.subgroupOf T').index ≤ (W.subgroupOf T).index
  let f : T ⧸ (W.subgroupOf T) → T' ⧸ (W'.subgroupOf T') :=
    fun q => Quotient.map' (fun t : T => (⟨t.val, Subgroup.mem_sup_left t.property⟩ : T'))
      (by
        intro a b hab
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        change a.val⁻¹ * b.val ∈ W'
        exact Subgroup.mem_sup_left (by simpa [Subgroup.mem_subgroupOf] using hab)) q
  have hsurj : Function.Surjective f := by
    intro q
    refine QuotientGroup.induction_on q ?_
    intro x
    rcases (hmemTZ x.val).mp x.property with ⟨t, ht, z, hz, hx⟩
    refine ⟨QuotientGroup.mk (⟨t, ht⟩ : T), ?_⟩
    change QuotientGroup.mk (⟨t, Subgroup.mem_sup_left ht⟩ : T') = QuotientGroup.mk x
    rw [QuotientGroup.eq]
    rw [Subgroup.mem_subgroupOf]
    change t⁻¹ * x.val ∈ W'
    rw [hx]
    have h2 : t⁻¹ * (t * z) = z := by group
    rw [h2]
    exact Subgroup.mem_sup_right hz
  exact Nat.card_le_card_of_surjective f hsurj

variable [Finite E]

theorem outer_card_le_of_index_bounds {Q : QuadraticForm K E} (h : Q.Anisotropic)
    {d : ℕ} (hd : 3 ≤ d)
    (he : ¬(d = 4 ∧ Module.finrank K E = 0))
    {m r : ℕ} (hidx12 : (Omega (form Q d)).index ≤ m)
    (hfac : ((orthSemiSimHom (form Q d)).range ⊔ scalarsSub (form Q d)).index ≤ r) :
    Nat.card (OuterAut (POmega Q d)) ≤ m * r := by
  haveI : Finite (SemiSim (form Q d)) := semiSim_finite _
  have hsurj : Function.Surjective (simAutHom (form Q d)) :=
    paired_simAut_surjective (Q := Q) h d hd he
  let ψ : SemiSim (form Q d) →* OuterAut (POmega Q d) :=
    (QuotientGroup.mk' (innerAut (POmega Q d))).comp (simAutHom (form Q d))
  have hψ : Function.Surjective ψ :=
    (QuotientGroup.mk'_surjective (innerAut (POmega Q d))).comp hsurj
  have hH : omegaSub (form Q d) ⊔ scalarsSub (form Q d) ≤ ψ.ker := by
    apply sup_le
    · intro A hA
      rw [MonoidHom.mem_ker]
      change (QuotientGroup.mk' (innerAut (POmega Q d)))
        (simAutHom (form Q d) A) = 1
      exact (QuotientGroup.eq_one_iff _).mpr (simAutHom_omegaSub_inner (form Q d) hA)
    · intro A hA
      rw [MonoidHom.mem_ker]
      change (QuotientGroup.mk' (innerAut (POmega Q d)))
        (simAutHom (form Q d) A) = 1
      rw [simAutHom_scalarsSub hA, map_one]
  have hOuter1 : Nat.card (OuterAut (POmega Q d)) ≤
      Nat.card (SemiSim (form Q d) ⧸ (omegaSub (form Q d) ⊔ scalarsSub (form Q d))) := by
    let e := QuotientGroup.quotientKerEquivOfSurjective ψ hψ
    have hcard : Nat.card (OuterAut (POmega Q d)) =
        Nat.card (SemiSim (form Q d) ⧸ ψ.ker) :=
      (Nat.card_congr e.toEquiv).symm
    rw [hcard]
    have hsurj2 : Function.Surjective
        (fun r : SemiSim (form Q d) ⧸ (omegaSub (form Q d) ⊔ scalarsSub (form Q d)) =>
          Quotient.map' (fun x : SemiSim (form Q d) => x)
            (fun a b hab => by
              rw [QuotientGroup.leftRel_apply] at hab ⊢
              exact hH hab) r) := by
      intro r
      refine QuotientGroup.induction_on r ?_
      intro x
      exact ⟨QuotientGroup.mk x, rfl⟩
    exact Nat.card_le_card_of_surjective _ hsurj2
  have hidx : (omegaSub (form Q d) ⊔ scalarsSub (form Q d)).index =
      (omegaSub (form Q d) ⊔ scalarsSub (form Q d)).relIndex
        ((orthSemiSimHom (form Q d)).range ⊔ scalarsSub (form Q d)) *
      ((orthSemiSimHom (form Q d)).range ⊔ scalarsSub (form Q d)).index := by
    apply (Subgroup.relIndex_mul_index _).symm
    apply sup_le
    · exact le_trans (omegaSub_le_isomSub (form Q d)) le_sup_left
    · exact le_sup_right
  have h1 : (omegaSub (form Q d) ⊔ scalarsSub (form Q d)).relIndex
        ((orthSemiSimHom (form Q d)).range ⊔ scalarsSub (form Q d)) ≤
      (Omega (form Q d)).index := by
    calc (omegaSub (form Q d) ⊔ scalarsSub (form Q d)).relIndex
          ((orthSemiSimHom (form Q d)).range ⊔ scalarsSub (form Q d))
        ≤ (omegaSub (form Q d)).relIndex (orthSemiSimHom (form Q d)).range :=
          relIndex_sup_le _ _ _ (omegaSub_le_isomSub (form Q d))
            (fun t ht z hz => isomSub_commute_scalars (form Q d) ht hz)
      _ = (Omega (form Q d)).index := isomSub_relIndex (form Q d)
  have hHidx : (omegaSub (form Q d) ⊔ scalarsSub (form Q d)).index ≤ m * r := by
    rw [hidx]
    calc (omegaSub (form Q d) ⊔ scalarsSub (form Q d)).relIndex
          ((orthSemiSimHom (form Q d)).range ⊔ scalarsSub (form Q d)) *
          ((orthSemiSimHom (form Q d)).range ⊔ scalarsSub (form Q d)).index
        ≤ (Omega (form Q d)).index * r := Nat.mul_le_mul h1 hfac
      _ ≤ m * r := Nat.mul_le_mul_right r hidx12
  calc Nat.card (OuterAut (POmega Q d))
      ≤ Nat.card (SemiSim (form Q d) ⧸ (omegaSub (form Q d) ⊔ scalarsSub (form Q d))) := hOuter1
    _ = (omegaSub (form Q d) ⊔ scalarsSub (form Q d)).index := rfl
    _ ≤ m * r := hHidx

/-- In characteristic two the outer automorphism group divides twice the
field automorphism group, provided the derived index is at most two. -/
theorem outer_card_dvd_of_char_two {Q : QuadraticForm K E} (h : Q.Anisotropic)
    {d : ℕ} (hd : 3 ≤ d)
    (he : ¬(d = 4 ∧ Module.finrank K E = 0))
    (h2 : (2 : K) = 0)
    (hidx : (Omega (form Q d)).index ≤ 2) :
    Nat.card (OuterAut (POmega Q d)) ∣ 2 * Nat.card (K ≃+* K) := by
  haveI : Finite (SemiSim (form Q d)) := semiSim_finite _
  have hsurj : Function.Surjective (simAutHom (form Q d)) :=
    paired_simAut_surjective (Q := Q) h d hd he
  let ψ : SemiSim (form Q d) →* OuterAut (POmega Q d) :=
    (QuotientGroup.mk' (innerAut (POmega Q d))).comp (simAutHom (form Q d))
  have hψ : Function.Surjective ψ :=
    (QuotientGroup.mk'_surjective (innerAut (POmega Q d))).comp hsurj
  let H : Subgroup (SemiSim (form Q d)) := omegaSub (form Q d) ⊔ scalarsSub (form Q d)
  let A : Subgroup (SemiSim (form Q d)) :=
    (orthSemiSimHom (form Q d)).range ⊔ scalarsSub (form Q d)
  have hHker : H ≤ ψ.ker := by
    apply sup_le
    · intro X hX
      rw [MonoidHom.mem_ker]
      change (QuotientGroup.mk' (innerAut (POmega Q d)))
        (simAutHom (form Q d) X) = 1
      exact (QuotientGroup.eq_one_iff _).mpr (simAutHom_omegaSub_inner (form Q d) hX)
    · intro X hX
      rw [MonoidHom.mem_ker]
      change (QuotientGroup.mk' (innerAut (POmega Q d)))
        (simAutHom (form Q d) X) = 1
      rw [simAutHom_scalarsSub hX, map_one]
  have hHleA : H ≤ A := sup_le
    (le_trans (omegaSub_le_isomSub (form Q d)) le_sup_left) le_sup_right
  have hrelH : H.relIndex A ≤ 2 := by
    calc H.relIndex A
        ≤ (omegaSub (form Q d)).relIndex (orthSemiSimHom (form Q d)).range :=
          relIndex_sup_le _ _ _ (omegaSub_le_isomSub (form Q d))
            (fun t ht z hz => isomSub_commute_scalars (form Q d) ht hz)
      _ = (Omega (form Q d)).index := isomSub_relIndex (form Q d)
      _ ≤ 2 := hidx
  have hrelHdvd : H.relIndex A ∣ 2 := by
    have hpos : 0 < H.relIndex A := by
      haveI : Nonempty (A ⧸ H.subgroupOf A) := ⟨QuotientGroup.mk 1⟩
      exact Nat.card_pos
    have hcases : H.relIndex A = 1 ∨ H.relIndex A = 2 := by omega
    rcases hcases with h1 | h2v
    · rw [h1]; exact one_dvd 2
    · rw [h2v]
  have hAle : A ≤ (sigmaHom (form Q d)).ker :=
    sup_le (isomSub_le_lin (form Q d)) (scalars_le_lin (form Q d))
  have hrelA1 : A.relIndex (sigmaHom (form Q d)).ker = 1 := by
    have hle1 : A.relIndex (sigmaHom (form Q d)).ker ≤ 1 := by
      have hk := ker_shiftHom (form Q d)
      calc A.relIndex (sigmaHom (form Q d)).ker
          = (shiftHom (form Q d)).ker.index := by
            show (A.subgroupOf (sigmaHom (form Q d)).ker).index = _
            rw [← hk]
        _ = Nat.card (shiftHom (form Q d)).range := Subgroup.index_ker _
        _ ≤ Nat.card (Kˣ ⧸ squaresSub K) :=
            Nat.card_le_card_of_injective
              (fun x : (shiftHom (form Q d)).range => (x : Kˣ ⧸ squaresSub K))
              Subtype.val_injective
        _ = (squaresSub K).index := (Subgroup.index_eq_card (squaresSub K)).symm
        _ = 1 := squaresSub_index_eq_one_of_char_two K h2
    have hpos : 0 < A.relIndex (sigmaHom (form Q d)).ker := by
      haveI : Nonempty ((sigmaHom (form Q d)).ker ⧸ A.subgroupOf (sigmaHom (form Q d)).ker) :=
        ⟨QuotientGroup.mk 1⟩
      exact Nat.card_pos
    omega
  have hAindex : A.index ∣ Nat.card (K ≃+* K) := by
    have hAeq : A.index = Nat.card (sigmaHom (form Q d)).range := by
      calc A.index = A.relIndex (sigmaHom (form Q d)).ker *
            (sigmaHom (form Q d)).ker.index :=
            (Subgroup.relIndex_mul_index hAle).symm
        _ = Nat.card (sigmaHom (form Q d)).range := by
            rw [hrelA1, one_mul]
            exact Subgroup.index_ker _
    rw [hAeq]
    exact (sigmaHom (form Q d)).range.card_subgroup_dvd_card
  have hHindex : H.index ∣ 2 * Nat.card (K ≃+* K) := by
    have hmul : H.index = H.relIndex A * A.index :=
      (Subgroup.relIndex_mul_index hHleA).symm
    rw [hmul]
    exact Nat.mul_dvd_mul hrelHdvd hAindex
  have houter_dvd : Nat.card (OuterAut (POmega Q d)) ∣ H.index := by
    let e := QuotientGroup.quotientKerEquivOfSurjective ψ hψ
    have hcard : Nat.card (OuterAut (POmega Q d)) =
        Nat.card (SemiSim (form Q d) ⧸ ψ.ker) := (Nat.card_congr e.toEquiv).symm
    rw [hcard]
    change ψ.ker.index ∣ H.index
    exact Subgroup.index_dvd_of_le hHker
  exact houter_dvd.trans hHindex

/-- In odd characteristic the relative index of the scalar-extended derived
subgroup in the scalar-extended isometry subgroup divides the derived index. -/
theorem omegaSupScalars_relIndex_dvd (Q : QuadraticForm K E) (d : ℕ) :
    ((omegaSub (form Q d) ⊔ scalarsSub (form Q d)).relIndex
      ((orthSemiSimHom (form Q d)).range ⊔ scalarsSub (form Q d))) ∣
      (Omega (form Q d)).index := by
  rw [relIndex_sup_eq_relIndex _ _ _
    (fun t ht z hz => isomSub_commute_scalars (form Q d) ht hz)]
  have hdvd := Subgroup.relIndex_dvd_of_le_left (L := (orthSemiSimHom (form Q d)).range)
    (H := omegaSub (form Q d)) (K := omegaSub (form Q d) ⊔ scalarsSub (form Q d))
    le_sup_left
  rwa [isomSub_relIndex] at hdvd

/-- In odd characteristic the outer automorphism group divides four times
the field-automorphism count times a divisor of the derived index. -/
theorem outer_card_dvd_of_odd {Q : QuadraticForm K E} (h : Q.Anisotropic)
    {d : ℕ} (hd : 3 ≤ d)
    (he : ¬(d = 4 ∧ Module.finrank K E = 0))
    (h2 : (2 : K) ≠ 0)
    (hidx : (Omega (form Q d)).index ∣ 4) :
    Nat.card (OuterAut (POmega Q d)) ∣ 8 * Nat.card (K ≃+* K) := by
  haveI : Finite (SemiSim (form Q d)) := semiSim_finite _
  have hsurj : Function.Surjective (simAutHom (form Q d)) :=
    paired_simAut_surjective (Q := Q) h d hd he
  let ψ : SemiSim (form Q d) →* OuterAut (POmega Q d) :=
    (QuotientGroup.mk' (innerAut (POmega Q d))).comp (simAutHom (form Q d))
  have hψ : Function.Surjective ψ :=
    (QuotientGroup.mk'_surjective (innerAut (POmega Q d))).comp hsurj
  let H : Subgroup (SemiSim (form Q d)) := omegaSub (form Q d) ⊔ scalarsSub (form Q d)
  let A : Subgroup (SemiSim (form Q d)) :=
    (orthSemiSimHom (form Q d)).range ⊔ scalarsSub (form Q d)
  have hHker : H ≤ ψ.ker := by
    apply sup_le
    · intro X hX
      rw [MonoidHom.mem_ker]
      change (QuotientGroup.mk' (innerAut (POmega Q d)))
        (simAutHom (form Q d) X) = 1
      exact (QuotientGroup.eq_one_iff _).mpr (simAutHom_omegaSub_inner (form Q d) hX)
    · intro X hX
      rw [MonoidHom.mem_ker]
      change (QuotientGroup.mk' (innerAut (POmega Q d)))
        (simAutHom (form Q d) X) = 1
      rw [simAutHom_scalarsSub hX, map_one]
  have hHleA : H ≤ A := sup_le
    (le_trans (omegaSub_le_isomSub (form Q d)) le_sup_left) le_sup_right
  have hrel : H.relIndex A ∣ (Omega (form Q d)).index :=
    omegaSupScalars_relIndex_dvd Q d
  have hA : A.index ∣ 2 * Nat.card (RingAut K) :=
    index_isom_scalars_dvd_of_odd (form Q d) h2
  have hHindex : H.index ∣ (Omega (form Q d)).index * (2 * Nat.card (RingAut K)) := by
    rw [← Subgroup.relIndex_mul_index hHleA]
    exact Nat.mul_dvd_mul hrel hA
  have houter_dvd : Nat.card (OuterAut (POmega Q d)) ∣ H.index := by
    let e := QuotientGroup.quotientKerEquivOfSurjective ψ hψ
    have hcard : Nat.card (OuterAut (POmega Q d)) =
        Nat.card (SemiSim (form Q d) ⧸ ψ.ker) := (Nat.card_congr e.toEquiv).symm
    rw [hcard]
    change ψ.ker.index ∣ H.index
    exact Subgroup.index_dvd_of_le hHker
  have htarget : H.index ∣ 8 * Nat.card (K ≃+* K) := by
    refine hHindex.trans ?_
    have h1 : (Omega (form Q d)).index * (2 * Nat.card (RingAut K)) ∣
        4 * (2 * Nat.card (RingAut K)) :=
      Nat.mul_dvd_mul_right hidx (2 * Nat.card (RingAut K))
    have hRing : Nat.card (RingAut K) = Nat.card (K ≃+* K) := rfl
    rw [hRing] at h1
    have hEq : 4 * (2 * Nat.card (K ≃+* K)) = 8 * Nat.card (K ≃+* K) := by ring
    rwa [hEq] at h1
  exact houter_dvd.trans htarget

theorem outer_card_le {Q : QuadraticForm K E} (h : Q.Anisotropic) {d : ℕ} (hd : 3 ≤ d)
    (he : ¬(d = 4 ∧ Module.finrank K E = 0))
    (hIdx : (Omega (form Q 2)).index ≤ 12) :
    Nat.card (OuterAut (POmega Q d)) ≤ 24 * Nat.card (K ≃+* K) := by
  have hidx12 : (Omega (form Q d)).index ≤ 12 := by
    have hb := omega_index_form_le (Q := Q) h (d - 2)
    rw [show d - 2 + 2 = d by omega] at hb
    exact hb.trans hIdx
  have hfac : ((orthSemiSimHom (form Q d)).range ⊔ scalarsSub (form Q d)).index ≤
      Nat.card (RingAut K) * 2 := index_isom_scalars_le (form Q d)
  calc Nat.card (OuterAut (POmega Q d)) ≤ 12 * (Nat.card (RingAut K) * 2) :=
        outer_card_le_of_index_bounds h hd he hidx12 hfac
    _ = 24 * Nat.card (K ≃+* K) := by ring

end OuterIndexBound

#print axioms squareHom_ker_card_le_two
#print axioms squaresSub_index_le_two
#print axioms orthSemiSimHom_injective
#print axioms omegaSub_eq_map
#print axioms omegaSub_le_isomSub
#print axioms isomSub_relIndex
#print axioms isomSub_le_lin
#print axioms scalars_le_lin
#print axioms isomSub_commute_scalars
#print axioms linMul_scalarKer
#print axioms linMul_eq_one_of_isom
#print axioms mem_sup_of_commute
#print axioms ker_shiftHom
#print axioms index_isom_scalars_le
#print axioms relIndex_sup_eq_relIndex
#print axioms relIndex_sup_le
#print axioms squaresSub_index_eq_one_of_card_two
#print axioms index_isom_scalars_le_of_card_two
#print axioms ringAut_card_le_one_of_card_two
#print axioms squareHom_ker_card_eq_two_of_odd
#print axioms squaresSub_index_eq_two_of_odd
#print axioms squares_card_eq_of_odd
#print axioms squaresSub_index_eq_one_of_char_two
#print axioms index_isom_scalars_le_of_char_two
#print axioms index_isom_scalars_dvd_of_odd
#print axioms omegaSupScalars_relIndex_dvd
#print axioms outer_card_dvd_of_odd
#print axioms outer_card_dvd_of_char_two
#print axioms outer_card_le_of_index_bounds
#print axioms outer_card_le

end
end HS.AlmostSimple.Quadratic
