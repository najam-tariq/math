module

public import Witness.QuadParabolicBound
public import Witness.QuadParabolic
public import Witness.DegreeBound

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement Pointwise
namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open QuadraticMap

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]
variable (q : QuadraticForm K W)


section General

variable {G : Type} [Group G]

theorem card_subgroupOf_eq (H T : Subgroup G) (hHT : H ≤ T) :
    Nat.card ↥(H.subgroupOf T) = Nat.card ↥H :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHT).toEquiv

theorem card_subgroupOf_inf (H T : Subgroup G) :
    Nat.card ↥(H.subgroupOf T) = Nat.card ↥(H ⊓ T) := by
  apply Nat.card_congr
  exact { toFun := fun t => ⟨(t.val : G), ⟨t.property, t.val.property⟩⟩
          invFun := fun h => ⟨⟨h.val, h.property.2⟩, h.property.1⟩
          left_inv := by intro t; rfl
          right_inv := by intro h; rfl }

variable [Finite G]

theorem relIndex_sup_eq_relIndex_of_normal (H T : Subgroup G) [T.Normal] :
    H.relIndex (H ⊔ T) = H.relIndex T := by
  set Q := H ⊔ T with hQ
  have hHQ : H ≤ Q := le_sup_left
  have hTQ : T ≤ Q := le_sup_right
  have hQT : T.relIndex Q = T.relIndex H := by
    rw [hQ]; exact Subgroup.relIndex_sup_right H T
  have e1 : H.relIndex Q * Nat.card ↥H = Nat.card ↥Q := by
    have h := Subgroup.index_mul_card (H.subgroupOf Q)
    rwa [card_subgroupOf_eq H Q hHQ] at h
  have e2 : T.relIndex Q * Nat.card ↥T = Nat.card ↥Q := by
    have h := Subgroup.index_mul_card (T.subgroupOf Q)
    rwa [card_subgroupOf_eq T Q hTQ] at h
  have e3 : H.relIndex T * Nat.card ↥(H ⊓ T) = Nat.card ↥T := by
    have h := Subgroup.index_mul_card (H.subgroupOf T)
    rwa [card_subgroupOf_inf H T] at h
  have e4 : T.relIndex H * Nat.card ↥(H ⊓ T) = Nat.card ↥H := by
    have h := Subgroup.index_mul_card (T.subgroupOf H)
    rw [card_subgroupOf_inf T H, inf_comm T H] at h
    exact h
  have hcpos : 0 < Nat.card ↥(H ⊓ T) := Nat.card_pos
  have hprod : H.relIndex Q * Nat.card ↥(H ⊓ T) = Nat.card ↥T := by
    have h6 : T.relIndex H * (H.relIndex Q * Nat.card ↥(H ⊓ T)) =
        T.relIndex H * Nat.card ↥T := by
      calc T.relIndex H * (H.relIndex Q * Nat.card ↥(H ⊓ T))
          = H.relIndex Q * (T.relIndex H * Nat.card ↥(H ⊓ T)) := by ring
        _ = H.relIndex Q * Nat.card ↥H := by rw [e4]
        _ = Nat.card ↥Q := e1
        _ = T.relIndex Q * Nat.card ↥T := e2.symm
        _ = T.relIndex H * Nat.card ↥T := by rw [hQT]
    have hpos : 0 < T.relIndex H := by
      apply Nat.pos_of_ne_zero
      exact Subgroup.index_ne_zero_of_finite
    exact Nat.mul_left_cancel hpos h6
  have hmul : H.relIndex Q * Nat.card ↥(H ⊓ T) =
      H.relIndex T * Nat.card ↥(H ⊓ T) := hprod.trans e3.symm
  exact Nat.mul_right_cancel hcpos hmul

end General

section Center

variable [Finite K]

theorem center_Omega_plane_eq_bot (h : TwoPairs q) (hK : Nat.card K = 2) :
    Subgroup.center (Omega (plane q)) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  obtain ⟨c, hc, he⟩ := plane_center q h hg
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hc
    exact one_ne_zero hc.symm
  have hc1 : c = 1 := eq_one_of_ne_zero' hK hc0
  apply Subtype.ext
  apply ortho_ext
  intro v
  rw [he v, hc1, one_smul]
  rfl

theorem bar_injective (h : TwoPairs q) (hK : Nat.card K = 2) :
    Function.Injective (bar (plane q)) := by
  intro a b hab
  have hz : a * b⁻¹ ∈ Subgroup.center (Omega (plane q)) := central_div hab
  rw [center_Omega_plane_eq_bot q h hK] at hz
  exact mul_inv_eq_one.mp (Subgroup.mem_bot.mp hz)

def barEquiv (h : TwoPairs q) (hK : Nat.card K = 2) :
    Omega (plane q) ≃* project (orth (plane q)) :=
  MulEquiv.ofBijective (bar (plane q))
    ⟨bar_injective q h hK, QuotientGroup.mk'_surjective _⟩

end Center

section Parabolic

variable [Finite K] [Finite W]
variable (h : TwoPairs q)

def transG : Subgroup (Omega (plane q)) := (translation q h).range
def liftG : Subgroup (Omega (plane q)) := (liftOmega q).range
def PreG : Subgroup (Omega (plane q)) := liftG q ⊔ transG q h

theorem translation_val (x : Multiplicative W) :
    (translation q h x).val = push q x.toAdd := rfl

theorem translation_injective : Function.Injective (translation q h) := by
  intro x y hxy
  exact point_injective q h (congrArg (bar (plane q)) hxy)

theorem liftHom_injective : Function.Injective (liftHom q) := by
  intro x y hxy
  have h' : lift q x = lift q y := Subtype.ext hxy
  have hx : pairEquiv q (lift q x) = x := (pairEquiv q).apply_symm_apply x
  have hy : pairEquiv q (lift q y) = y := (pairEquiv q).apply_symm_apply y
  rw [← hx, ← hy, h']

theorem liftOmega_injective : Function.Injective (liftOmega q) := by
  intro g k hgk
  have hv : (liftOmega q g).val = (liftOmega q k).val := congrArg Subtype.val hgk
  have h1 : liftHom q g.val = liftHom q k.val := hv
  have h2 : g.val = k.val := liftHom_injective q h1
  exact Subtype.ext h2

theorem liftOmega_conj_push (k : Omega q) (x : W) :
    liftOmega q k * ⟨push q x, push_mem q h x⟩ * (liftOmega q k)⁻¹ =
      ⟨push q (k.val.val x), push_mem q h (k.val.val x)⟩ := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  change (liftOmega q k).val * push q x * ((liftOmega q k).val)⁻¹ = push q (k.val.val x)
  have hval : (liftOmega q k).val = liftHom q k.val := rfl
  rw [hval]
  exact lift_push_conj q k.val x

theorem transG_inf_liftG : transG q h ⊓ liftG q = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  obtain ⟨hgT, hgM⟩ := hg
  obtain ⟨x, rfl⟩ := hgT
  obtain ⟨k, hk⟩ := hgM
  have ht := congrArg (fun z : Omega (plane q) => z.val.val (right K W)) hk
  try dsimp only at ht
  rw [show (liftOmega q k).val = liftHom q k.val from rfl, lift_right] at ht
  have htr : (translation q h x).val.val (right K W) = partnerVec q x.toAdd := by
    change (push q x.toAdd).val (right K W) = partnerVec q x.toAdd
    exact push_right q x.toAdd
  rw [htr] at ht
  have hx0 : x.toAdd = 0 := by
    have h2 := congrArg (fun v : PlaneSpace K W => v.2.2) ht
    simpa [right, partnerVec] using h2.symm
  have hx1 : x = 1 := Multiplicative.toAdd.injective (by simpa using hx0)
  rw [hx1, map_one]

theorem transG_commute {a b : Omega (plane q)} (ha : a ∈ transG q h) (hb : b ∈ transG q h) :
    Commute a b := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  rw [commute_iff_eq, ← map_mul, ← map_mul]
  congr 1
  apply Multiplicative.toAdd.injective
  simp [add_comm]

theorem liftOmega_conj_translation (k : Omega q) (x : Multiplicative W) :
    liftOmega q k * translation q h x * (liftOmega q k)⁻¹ =
      translation q h (Multiplicative.ofAdd (k.val.val x.toAdd)) := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  have hx : (translation q h x).val = push q x.toAdd := rfl
  have hy : (translation q h (Multiplicative.ofAdd (k.val.val x.toAdd))).val =
      push q (k.val.val x.toAdd) := rfl
  rw [hx, hy]
  have hv : (liftOmega q k).val = liftHom q k.val := rfl
  rw [hv]
  exact lift_push_conj q k.val x.toAdd

theorem liftG_le_normalizer :
    liftG q ≤ Subgroup.normalizer (transG q h : Set (Omega (plane q))) := by
  rintro g ⟨k, rfl⟩
  rw [Subgroup.mem_normalizer_iff]
  intro a
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Multiplicative.ofAdd (k.val.val x.toAdd),
      (liftOmega_conj_translation q h k x).symm⟩
  · intro hcon
    obtain ⟨y, hy⟩ := hcon
    have hinv : liftOmega q k⁻¹ = (liftOmega q k)⁻¹ := map_inv _ k
    refine ⟨Multiplicative.ofAdd ((k⁻¹).val.val y.toAdd), ?_⟩
    have hh := liftOmega_conj_translation q h k⁻¹ y
    rw [hinv] at hh
    calc translation q h (Multiplicative.ofAdd ((k⁻¹).val.val y.toAdd))
        = (liftOmega q k)⁻¹ * translation q h y * ((liftOmega q k)⁻¹)⁻¹ := hh.symm
      _ = (liftOmega q k)⁻¹ * (liftOmega q k * a * (liftOmega q k)⁻¹) * liftOmega q k := by
            rw [hy, inv_inv]
      _ = a := by group

theorem PreG_le_normalizer :
    PreG q h ≤ Subgroup.normalizer (transG q h : Set (Omega (plane q))) :=
  sup_le (liftG_le_normalizer q h) Subgroup.le_normalizer

def Tpre : Subgroup (PreG q h) := (transG q h).subgroupOf (PreG q h)
def Mpre : Subgroup (PreG q h) := (liftG q).subgroupOf (PreG q h)

theorem Tpre_normal : (Tpre q h).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer (PreG_le_normalizer q h)

theorem Tpre_inf_Mpre : Tpre q h ⊓ Mpre q h = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  obtain ⟨hxT, hxM⟩ := hx
  have hxT' : (x : Omega (plane q)) ∈ transG q h := hxT
  have hxM' : (x : Omega (plane q)) ∈ liftG q := hxM
  have hmem : (x : Omega (plane q)) ∈ transG q h ⊓ liftG q := ⟨hxT', hxM'⟩
  rw [transG_inf_liftG q h] at hmem
  have h1 : (x : Omega (plane q)) = 1 := Subgroup.mem_bot.mp hmem
  exact Subtype.ext h1

theorem Tpre_commute {a b : PreG q h} (ha : a ∈ Tpre q h) (hb : b ∈ Tpre q h) :
    Commute a b := by
  rw [commute_iff_eq]
  have ha' : (a : Omega (plane q)) ∈ transG q h := ha
  have hb' : (b : Omega (plane q)) ∈ transG q h := hb
  have h1 : (a : Omega (plane q)) * (b : Omega (plane q)) =
      (b : Omega (plane q)) * (a : Omega (plane q)) := by
    have h2 := transG_commute q h ha' hb'
    rwa [commute_iff_eq] at h2
  exact Subtype.ext h1

theorem exists_decomp_Mpre_Tpre (x : PreG q h) :
    ∃ m ∈ Mpre q h, ∃ t ∈ Tpre q h, m * t = x := by
  classical
  have hx : (x : Omega (plane q)) ∈ (↑(liftG q ⊔ transG q h) : Set (Omega (plane q))) :=
    x.property
  have hcoe : (↑(liftG q ⊔ transG q h) : Set (Omega (plane q))) =
      (liftG q : Set (Omega (plane q))) * (transG q h : Set (Omega (plane q))) :=
    Subgroup.coe_mul_of_left_le_normalizer_right (liftG q) (transG q h)
      (liftG_le_normalizer q h)
  rw [hcoe, Set.mem_mul] at hx
  obtain ⟨m0, hm0, t0, ht0, hmt⟩ := hx
  have hL : liftG q ≤ PreG q h := le_sup_left
  have hR : transG q h ≤ PreG q h := le_sup_right
  have hmP : m0 ∈ PreG q h := hL hm0
  have htP : t0 ∈ PreG q h := hR ht0
  refine ⟨⟨m0, hmP⟩, ?_, ⟨t0, htP⟩, ?_, ?_⟩
  · exact (Subgroup.mem_subgroupOf).mpr hm0
  · exact (Subgroup.mem_subgroupOf).mpr ht0
  · exact Subtype.ext hmt

theorem Mpre_sup_Tpre_top : Mpre q h ⊔ Tpre q h = ⊤ := by
  rw [eq_top_iff]
  intro x hx
  obtain ⟨m, hm, t, ht, rfl⟩ := exists_decomp_Mpre_Tpre q h x
  have hnt : (Tpre q h).Normal := Tpre_normal q h
  have hLE : Mpre q h ≤ Subgroup.normalizer (Tpre q h : Set (PreG q h)) := by
    rw [Subgroup.normalizer_eq_top_iff.mpr hnt]
    exact le_top
  have hcoe : (↑(Mpre q h ⊔ Tpre q h) : Set (PreG q h)) =
      (Mpre q h : Set (PreG q h)) * (Tpre q h : Set (PreG q h)) :=
    Subgroup.coe_mul_of_left_le_normalizer_right (Mpre q h) (Tpre q h) hLE
  have hmem : m * t ∈ (↑(Mpre q h ⊔ Tpre q h) : Set (PreG q h)) := by
    rw [hcoe, Set.mem_mul]
    exact ⟨m, hm, t, ht, rfl⟩
  exact hmem

theorem index_eq_subgroupOf_Mpre (Q : Subgroup (PreG q h)) (hTQ : Tpre q h ≤ Q) :
    (Q.subgroupOf (Mpre q h)).index = Q.index := by
  classical
  set K := Q.subgroupOf (Mpre q h) with hK
  let Φ : (Mpre q h ⧸ K) → (PreG q h ⧸ Q) :=
    Quotient.map (fun m : Mpre q h => (m : PreG q h)) (by
      intro m m' hmm
      have hmm' : m⁻¹ * m' ∈ K := by
        have h1 : QuotientGroup.leftRel K m m' := hmm
        exact QuotientGroup.leftRel_apply.mp h1
      have hmm'' : (((m⁻¹ * m') : Mpre q h) : PreG q h) ∈ Q :=
        (Subgroup.mem_subgroupOf).mp hmm'
      show QuotientGroup.leftRel Q (m : PreG q h) (m' : PreG q h)
      rw [QuotientGroup.leftRel_apply]
      simpa using hmm'')
  have hsurj : Function.Surjective Φ := by
    intro z
    induction z using Quotient.inductionOn' with
    | h x =>
      obtain ⟨m, hm, t, ht, hmt⟩ := exists_decomp_Mpre_Tpre q h x
      refine ⟨QuotientGroup.mk ⟨m, hm⟩, ?_⟩
      change QuotientGroup.mk (m : PreG q h) = QuotientGroup.mk x
      rw [QuotientGroup.eq]
      have htx : (m : PreG q h)⁻¹ * x ∈ Q := by
        rw [← hmt]
        have : (m : PreG q h)⁻¹ * (m * t) = t := by group
        rw [this]
        exact hTQ ht
      exact htx
  have hinj : Function.Injective Φ := by
    intro a b hab
    induction a using Quotient.inductionOn' with
    | h m =>
      induction b using Quotient.inductionOn' with
      | h m' =>
        change QuotientGroup.mk (m : PreG q h) = QuotientGroup.mk (m' : PreG q h) at hab
        rw [QuotientGroup.eq] at hab
        apply QuotientGroup.eq.mpr
        have hab' : ((m : PreG q h)⁻¹ * (m' : PreG q h)) ∈ Q := hab
        exact hab'
  have equiv := Equiv.ofBijective Φ ⟨hinj, hsurj⟩
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
  exact Nat.card_congr equiv

noncomputable def transEquiv : Multiplicative W ≃* transG q h :=
  MulEquiv.ofBijective ((translation q h).rangeRestrict)
    ⟨fun x y hxy => translation_injective q h (congrArg Subtype.val hxy),
     MonoidHom.rangeRestrict_surjective _⟩

noncomputable def transEquivPre : Multiplicative W ≃* Tpre q h :=
  (transEquiv q h).trans
    (Subgroup.subgroupOfEquivOfLe (show transG q h ≤ PreG q h from le_sup_right)).symm

noncomputable def liftEquiv : Omega q ≃* liftG q :=
  MulEquiv.ofBijective ((liftOmega q).rangeRestrict)
    ⟨fun a b hab => liftOmega_injective q (congrArg Subtype.val hab),
     MonoidHom.rangeRestrict_surjective _⟩

noncomputable def liftEquivPre : Omega q ≃* Mpre q h :=
  (liftEquiv q).trans
    (Subgroup.subgroupOfEquivOfLe (show liftG q ≤ PreG q h from le_sup_left)).symm

def Wsub (hK : Nat.card K = 2) (H : Subgroup (PreG q h)) : Submodule K W where
  carrier := { x : W | translation q h (Multiplicative.ofAdd x) ∈
      (H ⊓ Tpre q h).map (PreG q h).subtype }
  add_mem' := by
    intro x y hx hy
    change translation q h (Multiplicative.ofAdd (x + y)) ∈
      (H ⊓ Tpre q h).map (PreG q h).subtype
    have hxy : Multiplicative.ofAdd (x + y) =
        Multiplicative.ofAdd x * Multiplicative.ofAdd y := rfl
    have hx' : translation q h (Multiplicative.ofAdd x) ∈
        (H ⊓ Tpre q h).map (PreG q h).subtype := hx
    have hy' : translation q h (Multiplicative.ofAdd y) ∈
        (H ⊓ Tpre q h).map (PreG q h).subtype := hy
    rw [hxy, map_mul]
    exact Subgroup.mul_mem _ hx' hy'
  zero_mem' := by
    show translation q h (Multiplicative.ofAdd (0 : W)) ∈
      (H ⊓ Tpre q h).map (PreG q h).subtype
    have h0 : Multiplicative.ofAdd (0 : W) = 1 := rfl
    rw [h0, map_one]
    exact Subgroup.one_mem _
  smul_mem' := by
    intro a x hx
    by_cases ha : a = 0
    · rw [ha, zero_smul]
      show translation q h (Multiplicative.ofAdd (0 : W)) ∈
        (H ⊓ Tpre q h).map (PreG q h).subtype
      have h0 : Multiplicative.ofAdd (0 : W) = 1 := rfl
      rw [h0, map_one]
      exact Subgroup.one_mem _
    · have ha1 : a = 1 := eq_one_of_ne_zero' hK ha
      rw [ha1, one_smul]
      exact hx

theorem mem_Wsub_iff (hK : Nat.card K = 2) (H : Subgroup (PreG q h)) (x : W) :
    x ∈ Wsub q h hK H ↔ translation q h (Multiplicative.ofAdd x) ∈
      (H ⊓ Tpre q h).map (PreG q h).subtype := Iff.rfl

theorem mem_H0O_iff_translation (hK : Nat.card K = 2) (H : Subgroup (PreG q h))
    (z : Omega (plane q)) :
    z ∈ (H ⊓ Tpre q h).map (PreG q h).subtype ↔
      ∃ x : W, x ∈ Wsub q h hK H ∧
        translation q h (Multiplicative.ofAdd x) = z := by
  constructor
  · intro hz
    obtain ⟨g, hg, hgz⟩ := Subgroup.mem_map.mp hz
    have hgT : (g : Omega (plane q)) ∈ transG q h := hg.2
    obtain ⟨y, hy⟩ := hgT
    refine ⟨y.toAdd, ?_, ?_⟩
    · rw [mem_Wsub_iff]
      have hy' : Multiplicative.ofAdd y.toAdd = y := rfl
      rw [hy', hy]
      exact Subgroup.mem_map.mpr ⟨g, hg, rfl⟩
    · have hy' : Multiplicative.ofAdd y.toAdd = y := rfl
      rw [hy', hy]
      exact hgz
  · rintro ⟨x, hx, hxz⟩
    rw [mem_Wsub_iff] at hx
    rwa [← hxz]

theorem exists_of_mem_H0 (hK : Nat.card K = 2) (H : Subgroup (PreG q h))
    {g : ↥(H ⊓ Tpre q h)} :
    ∃ x : W, x ∈ Wsub q h hK H ∧
      translation q h (Multiplicative.ofAdd x) = (g : Omega (plane q)) := by
  have hgO : (g : Omega (plane q)) ∈ (H ⊓ Tpre q h).map (PreG q h).subtype :=
    Subgroup.mem_map.mpr ⟨g.val, g.property, rfl⟩
  exact (mem_H0O_iff_translation q h hK H _).mp hgO

theorem exists_of_mem_Wsub (hK : Nat.card K = 2) (H : Subgroup (PreG q h))
    {x : ↥(Wsub q h hK H)} :
    ∃ g : ↥(H ⊓ Tpre q h),
      translation q h (Multiplicative.ofAdd x.val) = (g : Omega (plane q)) := by
  have hxO : translation q h (Multiplicative.ofAdd x.val) ∈
      (H ⊓ Tpre q h).map (PreG q h).subtype := x.property
  obtain ⟨p, hp, hpz⟩ := Subgroup.mem_map.mp hxO
  exact ⟨⟨p, hp⟩, hpz.symm⟩

noncomputable def H0EquivWsub (hK : Nat.card K = 2) (H : Subgroup (PreG q h)) :
    ↥(H ⊓ Tpre q h) ≃ ↥(Wsub q h hK H) where
  toFun g :=
    ⟨Classical.choose (exists_of_mem_H0 q h hK H (g := g)),
     (Classical.choose_spec (exists_of_mem_H0 q h hK H (g := g))).1⟩
  invFun x := Classical.choose (exists_of_mem_Wsub q h hK H (x := x))
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    change ((Classical.choose (exists_of_mem_Wsub q h hK H
      (x := ⟨Classical.choose (exists_of_mem_H0 q h hK H (g := g)),
        (Classical.choose_spec (exists_of_mem_H0 q h hK H (g := g))).1⟩)) : ↥(H ⊓ Tpre q h)) :
        Omega (plane q)) = (g : Omega (plane q))
    have h1 := (Classical.choose_spec (exists_of_mem_H0 q h hK H (g := g))).2
    have h2 := Classical.choose_spec (exists_of_mem_Wsub q h hK H
      (x := ⟨Classical.choose (exists_of_mem_H0 q h hK H (g := g)),
        (Classical.choose_spec (exists_of_mem_H0 q h hK H (g := g))).1⟩))
    exact h2.symm.trans h1
  right_inv x := by
    apply Subtype.ext
    let g0 := Classical.choose (exists_of_mem_Wsub q h hK H (x := x))
    have h2 := Classical.choose_spec (exists_of_mem_Wsub q h hK H (x := x))
    have h1 := (Classical.choose_spec (exists_of_mem_H0 q h hK H (g := g0))).2
    change Classical.choose (exists_of_mem_H0 q h hK H (g := g0)) = x.val
    have h3 : Multiplicative.ofAdd (Classical.choose (exists_of_mem_H0 q h hK H (g := g0))) =
        Multiplicative.ofAdd x.val := by
      apply translation_injective q h
      exact h1.trans h2.symm
    have h4 := congrArg Multiplicative.toAdd h3
    simpa using h4

instance omegaSubmoduleAction : MulAction (Omega q) (Submodule K W) where
  smul g W' := W'.map (g.val.val : W →ₗ[K] W)
  one_smul W' := by
    change W'.map (((1 : Omega q).val.val) : W →ₗ[K] W) = W'
    have h1 : (((1 : Omega q).val.val) : W →ₗ[K] W) = LinearMap.id := by
      ext x
      rfl
    rw [h1, Submodule.map_id]
  mul_smul g h W' := by
    change W'.map (((g * h : Omega q).val.val) : W →ₗ[K] W) =
      (W'.map (h.val.val : W →ₗ[K] W)).map (g.val.val : W →ₗ[K] W)
    have hcomp : (((g * h : Omega q).val.val) : W →ₗ[K] W) =
        (g.val.val : W →ₗ[K] W).comp (h.val.val : W →ₗ[K] W) := by
      ext x
      rfl
    rw [hcomp, Submodule.map_comp]

theorem orbitSet_eq_orbit (W' : Submodule K W) :
    orbitSet q W' = MulAction.orbit (Omega q) W' := by
  ext x
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, hg.symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, hg.symm⟩

theorem mem_stabilizer_iff_sub (W' : Submodule K W) (g : Omega q) :
    g ∈ MulAction.stabilizer (Omega q) W' ↔
      ∀ x ∈ W', g.val.val x ∈ W' := by
  rw [MulAction.mem_stabilizer_iff]
  change W'.map (g.val.val : W →ₗ[K] W) = W' ↔ _
  constructor
  · intro hg x hx
    have hxmem : g.val.val x ∈ W'.map (g.val.val : W →ₗ[K] W) :=
      Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    rwa [hg] at hxmem
  · intro h
    haveI : Module.Finite K W := Module.Finite.of_finite
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.map_le_iff_le_comap]
      intro x hx
      exact h x hx
    · rw [LinearEquiv.finrank_map_eq]

def stabM (H : Subgroup (PreG q h)) : Subgroup (Mpre q h) :=
  (Subgroup.normalizer ((H ⊓ Tpre q h : Subgroup (PreG q h)) : Set (PreG q h))).comap
    (Mpre q h).subtype

theorem conj_mem_H0_of_mem_Q (H : Subgroup (PreG q h)) {x : PreG q h}
    (hx : x ∈ H ⊔ Tpre q h) {y : PreG q h} (hy : y ∈ H ⊓ Tpre q h) :
    x * y * x⁻¹ ∈ H ⊓ Tpre q h := by
  haveI hN : (Tpre q h).Normal := Tpre_normal q h
  have hcoe : (↑(H ⊔ Tpre q h) : Set (PreG q h)) =
      (H : Set (PreG q h)) * (Tpre q h : Set (PreG q h)) :=
    Subgroup.mul_normal H (Tpre q h)
  have hx' : x ∈ (↑(H ⊔ Tpre q h) : Set (PreG q h)) := hx
  rw [hcoe, Set.mem_mul] at hx'
  obtain ⟨a, ha, t, ht, hat⟩ := hx'
  have hcomm : t * y * t⁻¹ = y := by
    have hc : Commute t y := Tpre_commute q h ht hy.2
    rw [commute_iff_eq] at hc
    calc t * y * t⁻¹ = (y * t) * t⁻¹ := by rw [hc]
      _ = y := by group
  have hEq : x * y * x⁻¹ = a * y * a⁻¹ := by
    rw [← hat]
    calc a * t * y * (a * t)⁻¹ = a * (t * y * t⁻¹) * a⁻¹ := by group
      _ = a * y * a⁻¹ := by rw [hcomm]
  refine ⟨?_, ?_⟩
  · rw [hEq]
    exact H.mul_mem (H.mul_mem ha hy.1) (H.inv_mem ha)
  · rw [hEq]
    exact hN.conj_mem y hy.2 a

theorem Q_subgroupOf_Mpre_le_stabM (H : Subgroup (PreG q h)) :
    ((H ⊔ Tpre q h).subgroupOf (Mpre q h)) ≤ stabM q h H := by
  intro x hx
  rw [stabM, Subgroup.mem_comap, Subgroup.mem_normalizer_iff]
  have hxQ : (x : PreG q h) ∈ H ⊔ Tpre q h := (Subgroup.mem_subgroupOf).mp hx
  intro y
  constructor
  · intro hy
    exact conj_mem_H0_of_mem_Q q h H hxQ hy
  · intro hy
    have hxinv : (x : PreG q h)⁻¹ ∈ H ⊔ Tpre q h :=
      (H ⊔ Tpre q h).inv_mem hxQ
    have hz : (x : PreG q h)⁻¹ * ((x : PreG q h) * y * (x : PreG q h)⁻¹) *
        ((x : PreG q h)⁻¹)⁻¹ ∈ H ⊓ Tpre q h :=
      conj_mem_H0_of_mem_Q q h H hxinv hy
    have heq : (x : PreG q h)⁻¹ * ((x : PreG q h) * y * (x : PreG q h)⁻¹) *
        ((x : PreG q h)⁻¹)⁻¹ = y := by group
    rwa [heq] at hz

def liftInPre (g : Omega q) : PreG q h :=
  ⟨liftOmega q g, (show liftG q ≤ PreG q h from le_sup_left)
    (MonoidHom.mem_range.mpr ⟨g, rfl⟩)⟩

theorem liftEquivPre_coe (g : Omega q) :
    ((liftEquivPre q h g : Mpre q h) : PreG q h) = liftInPre q h g := by
  apply Subtype.ext
  rfl

theorem mem_H0_iff_mem_image (H : Subgroup (PreG q h)) {p : PreG q h} :
    p ∈ H ⊓ Tpre q h ↔
      (p : Omega (plane q)) ∈ (H ⊓ Tpre q h).map (PreG q h).subtype := by
  constructor
  · intro hp
    exact Subgroup.mem_map.mpr ⟨p, hp, rfl⟩
  · intro hp
    obtain ⟨a, ha, haz⟩ := Subgroup.mem_map.mp hp
    have h1 : a = p := Subtype.ext haz
    rwa [← h1]

theorem stabM_le_stabilizer (hK : Nat.card K = 2) (H : Subgroup (PreG q h)) :
    (stabM q h H).comap (liftEquivPre q h).toMonoidHom ≤
      MulAction.stabilizer (Omega q) (Wsub q h hK H) := by
  intro g hg
  rw [mem_stabilizer_iff_sub]
  have hgnorm : (liftEquivPre q h g : Mpre q h) ∈ stabM q h H :=
    Subgroup.mem_comap.mp hg
  rw [stabM, Subgroup.mem_comap, Subgroup.mem_normalizer_iff] at hgnorm
  rw [show (Mpre q h).subtype (liftEquivPre q h g) = liftInPre q h g from
    liftEquivPre_coe q h g] at hgnorm
  intro x hx
  rw [mem_Wsub_iff] at hx ⊢
  obtain ⟨p, hp, hpz⟩ := Subgroup.mem_map.mp hx
  have hpz' : (p : Omega (plane q)) = translation q h (Multiplicative.ofAdd x) := hpz
  have hconj : (liftInPre q h g * p * (liftInPre q h g)⁻¹) ∈ H ⊓ Tpre q h :=
    (hgnorm p).mp hp
  refine Subgroup.mem_map.mpr ⟨liftInPre q h g * p * (liftInPre q h g)⁻¹, hconj, ?_⟩
  change (liftOmega q g : Omega (plane q)) * (p : Omega (plane q)) *
      (liftOmega q g : Omega (plane q))⁻¹ =
    translation q h (Multiplicative.ofAdd (g.val.val x))
  rw [hpz']
  exact liftOmega_conj_translation q h g (Multiplicative.ofAdd x)

theorem preG_index_bound (hK : Nat.card K = 2) (hfr : Module.finrank K W = 6)
    {m : ℕ}
    (hprod : ∀ W' : Submodule K W, W' ≠ ⊥ → W' ≠ ⊤ →
      m ≤ (orbitSet q W').ncard * 2 ^ (6 - Module.finrank K ↥W'))
    (hm : m ≤ 2 ^ 6)
    (H : Subgroup (PreG q h)) (hH : ¬ Tpre q h ≤ H) :
    m ≤ H.index := by
  classical
  haveI hTnorm : (Tpre q h).Normal := Tpre_normal q h
  -- cardinalities
  have hcardW : Nat.card W = 2 ^ 6 := by
    letI := Fintype.ofFinite K
    letI := Fintype.ofFinite W
    have hKcard : Fintype.card K = 2 :=
      (Nat.card_eq_fintype_card (α := K)).symm.trans hK
    calc Nat.card W = Fintype.card W := Nat.card_eq_fintype_card
      _ = Fintype.card K ^ Module.finrank K W :=
          Module.card_eq_pow_finrank (K := K) (V := W)
      _ = 2 ^ 6 := by rw [hKcard, hfr]
  have hcardTpre : Nat.card ↥(Tpre q h) = 2 ^ 6 := by
    have h1 : Nat.card ↥(Tpre q h) = Nat.card (Multiplicative W) :=
      (Nat.card_congr (transEquivPre q h).toEquiv).symm
    have h2 : Nat.card (Multiplicative W) = Nat.card W :=
      Nat.card_congr (Multiplicative.toAdd (α := W))
    rw [h1, h2, hcardW]
  have hcardWsub : Nat.card ↥(Wsub q h hK H) =
      2 ^ Module.finrank K ↥(Wsub q h hK H) := by
    letI := Fintype.ofFinite K
    letI := Fintype.ofFinite ↥(Wsub q h hK H)
    have hKcard : Fintype.card K = 2 :=
      (Nat.card_eq_fintype_card (α := K)).symm.trans hK
    calc Nat.card ↥(Wsub q h hK H) = Fintype.card ↥(Wsub q h hK H) :=
          Nat.card_eq_fintype_card
      _ = Fintype.card K ^ Module.finrank K ↥(Wsub q h hK H) :=
          Module.card_eq_pow_finrank (K := K) (V := ↥(Wsub q h hK H))
      _ = 2 ^ Module.finrank K ↥(Wsub q h hK H) := by rw [hKcard]
  have hcardH0 : Nat.card ↥(H ⊓ Tpre q h) = Nat.card ↥(Wsub q h hK H) :=
    Nat.card_congr (H0EquivWsub q h hK H)
  have hcardHsub : Nat.card ↥(H.subgroupOf (Tpre q h)) =
      Nat.card ↥(Wsub q h hK H) := by
    rw [card_subgroupOf_inf H (Tpre q h)]
    exact hcardH0
  have hindT : H.relIndex (Tpre q h) * Nat.card ↥(Wsub q h hK H) = 2 ^ 6 := by
    have h := Subgroup.index_mul_card (H.subgroupOf (Tpre q h))
    rw [hcardHsub, hcardTpre] at h
    exact h
  have hk_le : Module.finrank K ↥(Wsub q h hK H) ≤ 6 := by
    have hle := Submodule.finrank_le (Wsub q h hK H)
    rw [hfr] at hle
    exact hle
  have hrel : H.relIndex (Tpre q h) = 2 ^ (6 - Module.finrank K ↥(Wsub q h hK H)) := by
    have heq : H.relIndex (Tpre q h) * 2 ^ Module.finrank K ↥(Wsub q h hK H) = 2 ^ 6 := by
      rw [← hcardWsub]
      exact hindT
    have hpow : 2 ^ (6 - Module.finrank K ↥(Wsub q h hK H)) *
        2 ^ Module.finrank K ↥(Wsub q h hK H) = 2 ^ 6 := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num) _) (heq.trans hpow.symm)
  -- index decomposition
  have hrelQ : H.relIndex (H ⊔ Tpre q h) = H.relIndex (Tpre q h) :=
    relIndex_sup_eq_relIndex_of_normal H (Tpre q h)
  have hindexH : H.index = H.relIndex (H ⊔ Tpre q h) * (H ⊔ Tpre q h).index :=
    (Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ Tpre q h)).symm
  -- bound on the quotient index via stabilizer
  have hle_index : (stabM q h H).index ≤
      ((H ⊔ Tpre q h).subgroupOf (Mpre q h)).index := by
    apply Nat.le_of_dvd
    · exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    · exact Subgroup.index_dvd_of_le (Q_subgroupOf_Mpre_le_stabM q h H)
  have hstab_eq : ((H ⊔ Tpre q h).subgroupOf (Mpre q h)).index =
      (H ⊔ Tpre q h).index :=
    index_eq_subgroupOf_Mpre q h (H ⊔ Tpre q h) (le_sup_right)
  have horbit_le : (orbitSet q (Wsub q h hK H)).ncard ≤ (stabM q h H).index := by
    rw [orbitSet_eq_orbit]
    have hStab : (MulAction.stabilizer (Omega q) (Wsub q h hK H)).index ≤
        ((stabM q h H).comap (liftEquivPre q h).toMonoidHom).index := by
      apply Nat.le_of_dvd
      · exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      · exact Subgroup.index_dvd_of_le (stabM_le_stabilizer q h hK H)
    rw [Subgroup.index_comap_of_surjective (H := stabM q h H)
      (f := (liftEquivPre q h).toMonoidHom) (liftEquivPre q h).surjective] at hStab
    rw [MulAction.index_stabilizer (Omega q) (Wsub q h hK H)] at hStab
    exact hStab
  have hQle : (orbitSet q (Wsub q h hK H)).ncard *
      2 ^ (6 - Module.finrank K ↥(Wsub q h hK H)) ≤ H.index := by
    calc (orbitSet q (Wsub q h hK H)).ncard *
          2 ^ (6 - Module.finrank K ↥(Wsub q h hK H))
        ≤ (stabM q h H).index * 2 ^ (6 - Module.finrank K ↥(Wsub q h hK H)) :=
          Nat.mul_le_mul_right _ horbit_le
      _ = 2 ^ (6 - Module.finrank K ↥(Wsub q h hK H)) * (stabM q h H).index :=
          mul_comm _ _
      _ ≤ 2 ^ (6 - Module.finrank K ↥(Wsub q h hK H)) * (H ⊔ Tpre q h).index := by
          apply Nat.mul_le_mul_left
          rw [← hstab_eq]
          exact hle_index
      _ = H.index := by
          rw [hindexH, hrelQ, hrel]
  by_cases hW0 : Wsub q h hK H = ⊥
  · -- trivial intersection case
    have hfin0 : Module.finrank K ↥(Wsub q h hK H) = 0 := by
      rw [hW0]
      exact finrank_bot K W
    have hrel64 : H.relIndex (H ⊔ Tpre q h) = 2 ^ 6 := by
      rw [hrelQ, hrel, hfin0]
    have hQpos : 1 ≤ (H ⊔ Tpre q h).index := by
      have hpos : 0 < (H ⊔ Tpre q h).index :=
        Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      omega
    have hbound : 64 ≤ H.index := by
      rw [hindexH, hrel64]
      have := Nat.mul_le_mul_left (2 ^ 6) hQpos
      norm_num at this ⊢
      omega
    have hm64 : m ≤ 64 := by norm_num at hm; omega
    omega
  · have hWt : Wsub q h hK H ≠ ⊤ := by
      intro htop
      apply hH
      have hWcard : Nat.card ↥(Wsub q h hK H) = 2 ^ 6 := by
        rw [hcardWsub]
        have hfr' : Module.finrank K ↥(Wsub q h hK H) = 6 := by
          rw [htop]
          rw [finrank_top]
          exact hfr
        rw [hfr']
      have hcard_eq : Nat.card ↥(Tpre q h) = Nat.card ↥(H ⊓ Tpre q h) := by
        rw [hcardH0, hWcard, hcardTpre]
      have hH0eq : H ⊓ Tpre q h = Tpre q h :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (le_of_eq hcard_eq)
      intro t ht
      have hmem : t ∈ H ⊓ Tpre q h := by rw [hH0eq]; exact ht
      exact hmem.1
    exact (hprod (Wsub q h hK H) hW0 hWt).trans hQle

theorem project_index_bound (h : TwoPairs q) (hK : Nat.card K = 2) (hfr : Module.finrank K W = 6)
    {m : ℕ}
    (hprod : ∀ W' : Submodule K W, W' ≠ ⊥ → W' ≠ ⊤ →
      m ≤ (orbitSet q W').ncard * 2 ^ (6 - Module.finrank K ↥W'))
    (hm : m ≤ 2 ^ 6)
    [IsSimpleGroup (project (orth (plane q)))] :
    ∀ H : Subgroup (project (orth (plane q))), H ≠ ⊤ → m ≤ H.index := by
  classical
  let be := barEquiv q h hK
  let P : Subgroup (project (orth (plane q))) := (PreG q h).map be.toMonoidHom
  let eP : PreG q h ≃* P := be.subgroupMap (PreG q h)
  let U : Subgroup P := (Tpre q h).map eP.toMonoidHom
  have hTne : Tpre q h ≠ ⊥ := by
    intro hbot
    haveI : Nontrivial W := by
      rw [← not_subsingleton_iff_nontrivial]
      intro hs
      have h0 : Module.finrank K W = 0 :=
        (Module.finrank_zero_iff (R := K) (M := W)).mpr hs
      rw [hfr] at h0
      norm_num at h0
    obtain ⟨x, hx0⟩ := exists_ne (0 : W)
    have hy : Multiplicative.ofAdd x ≠ (1 : Multiplicative W) := by
      intro h
      apply hx0
      have := congrArg Multiplicative.toAdd h
      simpa using this
    let el : PreG q h :=
      ⟨translation q h (Multiplicative.ofAdd x),
        (show transG q h ≤ PreG q h from le_sup_right)
          (MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd x, rfl⟩)⟩
    have hmemT : el ∈ Tpre q h := by
      rw [Tpre, Subgroup.mem_subgroupOf]
      exact MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd x, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmemT
    have h1 : translation q h (Multiplicative.ofAdd x) = 1 := by
      have := congrArg (fun z : PreG q h => (z : Omega (plane q))) hmemT
      simpa [el] using this
    exact hy (translation_injective q h (by rw [h1, map_one]))
  have hUne : U ≠ ⊥ := by
    intro hbot
    apply hTne
    rw [eq_bot_iff]
    intro x hx
    have hmem : eP x ∈ U := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact eP.injective (by rw [hmem, map_one])
  have hbound : ∀ H' : Subgroup P, ¬ U ≤ H' → m ≤ H'.index := by
    intro H' hH'
    let Hpre : Subgroup (PreG q h) := H'.comap eP.toMonoidHom
    have hmap : Hpre.map eP.toMonoidHom = H' := by
      rw [Subgroup.map_comap_eq, MonoidHom.range_eq_top.mpr eP.surjective, top_inf_eq]
    have hnot : ¬ Tpre q h ≤ Hpre := by
      intro hle
      apply hH'
      have hmono := Subgroup.map_mono hle (f := eP.toMonoidHom)
      rw [hmap] at hmono
      exact hmono
    have hb := preG_index_bound q h hK hfr hprod hm Hpre hnot
    have hi : H'.index = Hpre.index := by
      rw [← hmap]
      exact Subgroup.index_map_equiv Hpre eP
    rw [hi]
    exact hb
  exact index_ge_of_subgroup_bound P U hUne hbound

end Parabolic

section Final

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
variable (Q : QuadraticForm K E)

theorem minus_eight_index (h : Q.Anisotropic) (hs : Module.finrank K E = 2)
    (hK : Nat.card K = 2) [IsSimpleGroup (POmega Q 3)] :
    ∀ H : Subgroup (POmega Q 3), H ≠ ⊤ → 37 ≤ H.index := by
  let e0 : orth (form Q 3) ≃* orth (plane (form Q 2)) :=
    orthCongr (planeEquiv (K := K) (E := E) 2) (form Q 3) (plane (form Q 2))
      (planeEquiv_form Q 2)
  let e : project (orth (form Q 3)) ≃* project (orth (plane (form Q 2))) :=
    orthProjectCongr (form Q 3) (plane (form Q 2)) e0
  haveI : IsSimpleGroup (project (orth (plane (form Q 2)))) :=
    MulEquiv.isSimpleGroup e.symm
  have hfr : Module.finrank K (Space K E 2) = 6 := by
    rw [space_finrank, hs]
  have hprod : ∀ W' : Submodule K (Space K E 2), W' ≠ ⊥ → W' ≠ ⊤ →
      37 ≤ (orbitSet (form Q 2) W').ncard * 2 ^ (6 - Module.finrank K ↥W') :=
    fun W' hW0 hWt => minus_six_product_bound (Q := Q) hK h hs W' hW0 hWt
  have hbound := project_index_bound (q := form Q 2) (h := twoPairs_form Q 0)
    (hK := hK) (hfr := hfr) (m := 37) hprod (by norm_num)
  intro H hH
  have hH' : H.map e.toMonoidHom ≠ ⊤ := by
    intro htop
    apply hH
    rw [eq_top_iff]
    intro x hx
    have hmem : e x ∈ H.map e.toMonoidHom := by rw [htop]; trivial
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hmem
    have : y = x := e.injective hyx
    rwa [← this]
  have hb := hbound (H.map e.toMonoidHom) hH'
  have hrew : (H.map e.toMonoidHom).index = H.index := Subgroup.index_map_equiv H e
  exact hrew ▸ hb

theorem plus_eight_index (h : Q.Anisotropic) (hs : Module.finrank K E = 0)
    (hK : Nat.card K = 2) [IsSimpleGroup (POmega Q 4)] :
    ∀ H : Subgroup (POmega Q 4), H ≠ ⊤ → 51 ≤ H.index := by
  let e0 : orth (form Q 4) ≃* orth (plane (form Q 3)) :=
    orthCongr (planeEquiv (K := K) (E := E) 3) (form Q 4) (plane (form Q 3))
      (planeEquiv_form Q 3)
  let e : project (orth (form Q 4)) ≃* project (orth (plane (form Q 3))) :=
    orthProjectCongr (form Q 4) (plane (form Q 3)) e0
  haveI : IsSimpleGroup (project (orth (plane (form Q 3)))) :=
    MulEquiv.isSimpleGroup e.symm
  have hfr : Module.finrank K (Space K E 3) = 6 := by
    rw [space_finrank, hs]
  have hprod : ∀ W' : Submodule K (Space K E 3), W' ≠ ⊥ → W' ≠ ⊤ →
      51 ≤ (orbitSet (form Q 3) W').ncard * 2 ^ (6 - Module.finrank K ↥W') :=
    fun W' hW0 hWt => plus_six_product_bound (Q := Q) hK h hs W' hW0 hWt
  have hbound := project_index_bound (q := form Q 3) (h := twoPairs_form Q 1)
    (hK := hK) (hfr := hfr) (m := 51) hprod (by norm_num)
  intro H hH
  have hH' : H.map e.toMonoidHom ≠ ⊤ := by
    intro htop
    apply hH
    rw [eq_top_iff]
    intro x hx
    have hmem : e x ∈ H.map e.toMonoidHom := by rw [htop]; trivial
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hmem
    have : y = x := e.injective hyx
    rwa [← this]
  have hb := hbound (H.map e.toMonoidHom) hH'
  have hrew : (H.map e.toMonoidHom).index = H.index := Subgroup.index_map_equiv H e
  exact hrew ▸ hb

/-- Transport a proper-subgroup index bound along a group isomorphism. -/
theorem index_bound_of_equiv {G H : Type} [Group G] [Group H] (e : G ≃* H) {m : Nat}
    (h : ∀ K : Subgroup H, K ≠ ⊤ → m ≤ K.index) :
    ∀ K : Subgroup G, K ≠ ⊤ → m ≤ K.index := by
  intro K hK
  have hK' : K.map e.toMonoidHom ≠ ⊤ := by
    intro htop
    apply hK
    rw [eq_top_iff]
    intro x hx
    have hmem : e x ∈ K.map e.toMonoidHom := by rw [htop]; trivial
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hmem
    have : y = x := e.injective hyx
    rwa [← this]
  have hb := h (K.map e.toMonoidHom) hK'
  have hrew : (K.map e.toMonoidHom).index = K.index := Subgroup.index_map_equiv K e
  exact hrew ▸ hb


end Final

end
#print axioms card_subgroupOf_eq
#print axioms card_subgroupOf_inf
#print axioms relIndex_sup_eq_relIndex_of_normal
#print axioms center_Omega_plane_eq_bot
#print axioms bar_injective
#print axioms barEquiv
#print axioms translation_val
#print axioms translation_injective
#print axioms liftHom_injective
#print axioms liftOmega_injective
#print axioms liftOmega_conj_push
#print axioms transG_inf_liftG
#print axioms transG_commute
#print axioms liftOmega_conj_translation
#print axioms liftG_le_normalizer
#print axioms PreG_le_normalizer
#print axioms Tpre_normal
#print axioms Tpre_inf_Mpre
#print axioms Tpre_commute
#print axioms exists_decomp_Mpre_Tpre
#print axioms Mpre_sup_Tpre_top
#print axioms index_eq_subgroupOf_Mpre
#print axioms transEquiv
#print axioms transEquivPre
#print axioms liftEquiv
#print axioms liftEquivPre
#print axioms mem_Wsub_iff
#print axioms mem_H0O_iff_translation
#print axioms exists_of_mem_H0
#print axioms exists_of_mem_Wsub
#print axioms H0EquivWsub
#print axioms orbitSet_eq_orbit
#print axioms mem_stabilizer_iff_sub
#print axioms conj_mem_H0_of_mem_Q
#print axioms Q_subgroupOf_Mpre_le_stabM
#print axioms liftInPre
#print axioms liftEquivPre_coe
#print axioms mem_H0_iff_mem_image
#print axioms stabM_le_stabilizer
#print axioms preG_index_bound
#print axioms project_index_bound
#print axioms minus_eight_index
#print axioms plus_eight_index
#print axioms index_bound_of_equiv

end HS.AlmostSimple.Quadratic
