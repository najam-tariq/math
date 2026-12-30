module

public import Witness.ProjectiveBinaryRank
public import Witness.SimpleOrder168
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple

private abbrev Mat := Matrix (Fin 5) (Fin 5) (ZMod 2)

private def A : BinarySL 5 := ⟨!![0,0,0,0,1; 1,0,0,0,0; 0,1,0,0,0; 0,0,1,0,1; 0,0,0,1,0], by decide +kernel⟩
private def B : BinarySL 5 := ⟨!![0,1,0,0,0; 0,0,1,0,0; 1,1,0,1,0; 0,0,0,0,1; 1,1,0,0,0], by decide +kernel⟩

def binaryFiveTransvection : BinarySL 5 :=
  ⟨Matrix.transvection 0 1 1, (TransvectionStruct.det ⟨0,1,by decide,1⟩)⟩

private local instance : DecidableEq (BinarySL 5) :=
  inferInstanceAs (DecidableEq {m : Mat // m.det=1})

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem binaryFive_transvection_factor : ∃ a b : BinarySL 5,
    a^31=1 ∧ b^31=1 ∧ a*b=binaryFiveTransvection := by
  exact ⟨A, B, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem binaryFive_card : Nat.card (BinarySL 5) = 9999360 := by
  rw [binarySl_card]
  decide +kernel

theorem binaryFive_transvection_mem_normal (N : Subgroup (BinarySL 5)) [N.Normal]
    (h31 : 31 ∣ Nat.card N) : binaryFiveTransvection ∈ N := by
  let f := QuotientGroup.mk' N
  have hQ : ¬31 ∣ Nat.card (BinarySL 5 ⧸ N) := by
    intro hq
    have hd := Nat.mul_dvd_mul h31 hq
    change _ ∣ Nat.card N * N.index at hd
    rw [N.card_mul_index,binaryFive_card] at hd
    exact (by decide : ¬ ((31*31:ℕ)∣9999360)) hd
  have hm (g : BinarySL 5) (hp : g^31=1) : g ∈ N := by
    have hd : orderOf (f g) ∣ 31 := orderOf_dvd_of_pow_eq_one (by rw [←map_pow,hp,map_one])
    have ho : orderOf (f g) = 1 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 31)).mp hd with h | h
      · exact h
      · exact (hQ (h ▸ orderOf_dvd_natCard (f g))).elim
    have hg : g ∈ f.ker := orderOf_eq_one_iff.mp ho
    rwa [QuotientGroup.ker_mk'] at hg
  obtain ⟨a,b,ha,hb,hab⟩ := binaryFive_transvection_factor
  exact hab ▸ N.mul_mem (hm a ha) (hm b hb)

#print axioms binaryFive_transvection_mem_normal

private abbrev V := Fin 5 → ZMod 2
private abbrev e (i : Fin 5) : V := Pi.single i 1
private abbrev Point := {v : V // v ≠ 0}

private local instance : MulAction (BinarySL 5) Point where
  smul g v := ⟨SpecialLinearGroup.toLin' g v.1,
    (SpecialLinearGroup.toLin' g).map_ne_zero_iff.mpr v.2⟩
  one_smul v := Subtype.ext (congrFun
    (congrArg (fun f : V ≃ₗ[ZMod 2] V => (f : V → V))
      (map_one (SpecialLinearGroup.toLin' (n := Fin 5) (R := ZMod 2)))) v.1)
  mul_smul g h v := Subtype.ext (congrFun
    (congrArg (fun f : V ≃ₗ[ZMod 2] V => (f : V → V))
      (map_mul SpecialLinearGroup.toLin' g h)) v.1)

private theorem pointCard : Nat.card Point = 31 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private def pt (i : Fin 5) : Point := ⟨e i,by intro h; have h' := congrFun h i; simp at h'⟩

private theorem fixes_points_only_one (g : BinarySL 5) (h : ∀ x : Point, g • x = x) : g=1 := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  change _ = (1 : Mat).mulVec (e i)
  rw [Matrix.one_mulVec]
  exact congrArg Subtype.val (h (pt i))

private local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
private local instance : DecidableEq (BinarySL 5) :=
  inferInstanceAs (DecidableEq {m : Mat // m.det=1})

set_option maxRecDepth 20000 in
private theorem orderA : orderOf A = 31 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)

private theorem movesFirst : A • pt 0 ≠ pt 0 := by
  intro h
  have q := congrArg (fun v : Point => v.val 0) h
  change (A.val.mulVec (e 0)) 0 = e 0 0 at q
  rw [Matrix.mulVec_single_one] at q
  exact (by decide : A.val 0 0 ≠ e 0 0) q

private theorem cyclic_orbit_eq_univ (g : BinarySL 5) (hg : orderOf g = 31)
    (p : Point) (hp : g • p ≠ p) : MulAction.orbit (Subgroup.zpowers g) p = Set.univ := by
  let P := Subgroup.zpowers g
  have hP : Nat.card P = 31 := (Nat.card_zpowers g).trans hg
  let U := MulAction.orbit P p
  let S := MulAction.stabilizer P p
  have hcard : Nat.card S * U.ncard = 31 := by
    rw [← MulAction.index_stabilizer P p]
    exact S.card_mul_index.trans hP
  have hD : U.ncard ∣ 31 := ⟨Nat.card S, by rw [← hcard,mul_comm]⟩
  have hne : U.ncard ≠ 1 := by
    intro h
    have hs : Subsingleton U := (Nat.card_eq_one_iff_unique.mp (by rwa [Nat.card_coe_set_eq])).1
    let x : U := ⟨p, 1, one_smul _ _⟩
    let y : U := ⟨g • p, ⟨g,Subgroup.mem_zpowers g⟩,rfl⟩
    exact hp (congrArg Subtype.val (hs.elim y x))
  have hU : U = Set.univ := (Set.eq_univ_iff_ncard _).mpr
    ((Or.resolve_left ((Nat.dvd_prime (by decide : Nat.Prime 31)).mp hD) hne).trans pointCard.symm)
  exact hU

private theorem binaryFive_pretransitive : MulAction.IsPretransitive (BinarySL 5) Point := by
  let P := Subgroup.zpowers A
  have hU := cyclic_orbit_eq_univ A orderA (pt 0) movesFirst
  have hall (p : Point) : ∃ g : BinarySL 5, g • pt 0 = p := by
    have hp : p ∈ MulAction.orbit P (pt 0) := hU ▸ Set.mem_univ _
    obtain ⟨g,hg⟩ := hp
    exact ⟨g,hg⟩
  constructor
  intro p q
  obtain ⟨g,hg⟩ := hall p
  obtain ⟨h,hh⟩ := hall q
  exact ⟨h*g⁻¹,by rw [SemigroupAction.mul_smul,← hg,inv_smul_smul,hh]⟩

/-- The actual matrix action as a monoid hom into linear endomorphisms. -/
def binaryFiveEnd : BinarySL 5 →* Module.End (ZMod 2) (Fin 5 → ZMod 2) where
  toFun g := Matrix.toLin' g.val
  map_one' := Matrix.toLin'_one
  map_mul' _ _ := Matrix.toLin'_mul _ _

theorem binaryFive_power_orbit_of_order (g : BinarySL 5) (hg : orderOf g = 31)
    (x y : Fin 5 → ZMod 2) (hx : x≠0) (hy : y≠0) :
    ∃ n : ℕ, ((binaryFiveEnd g)^n) x = y := by
  let P := Subgroup.zpowers g
  obtain ⟨p,hp⟩ : ∃ p : Point, g • p ≠ p := by
    by_contra! h
    have h1 := fixes_points_only_one g h
    rw [h1,orderOf_one] at hg
    contradiction
  have hU := cyclic_orbit_eq_univ g hg p hp
  have hOrbit (z : Point) : ∃ w : P, w • p = z := by
    have hz : z ∈ MulAction.orbit P p := hU ▸ Set.mem_univ _
    exact hz
  let x' : Point := ⟨x,hx⟩
  let y' : Point := ⟨y,hy⟩
  obtain ⟨a,ha⟩ := hOrbit x'
  obtain ⟨b,hb⟩ := hOrbit y'
  let w : P := b*a⁻¹
  have hw : w • x' = y' := by
    dsimp only [w]
    rw [SemigroupAction.mul_smul,← ha,inv_smul_smul,hb]
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr w.property
  have hxy := congrArg (fun z : Point => z.val) hw
  change binaryFiveEnd w.val x = y at hxy
  rw [← hn,map_pow] at hxy
  exact ⟨n,hxy⟩

#print axioms binaryFive_power_orbit_of_order

theorem binaryFive_normal_card_dvd (N : Subgroup (BinarySL 5)) [N.Normal] (hN : N ≠ ⊥) :
    31 ∣ Nat.card N := by
  letI := binaryFive_pretransitive
  letI : MulAction.IsPreprimitive (BinarySL 5) Point :=
    MulAction.IsPreprimitive.of_prime_card (pointCard ▸ (by decide : Nat.Prime 31))
  have hfix : MulAction.fixedPoints N Point ≠ Set.univ := by
    intro h
    apply hN
    apply bot_unique
    intro g hg
    apply Subgroup.mem_bot.mpr
    apply fixes_points_only_one
    intro p
    have hp : p ∈ MulAction.fixedPoints N Point := h ▸ Set.mem_univ _
    exact hp ⟨g,hg⟩
  letI : MulAction.IsPretransitive N Point :=
    MulAction.IsQuasiPreprimitive.isPretransitive_of_normal hfix
  have hc := (MulAction.stabilizer N (pt 0)).card_mul_index
  rw [MulAction.index_stabilizer_of_transitive,pointCard,mul_comm] at hc
  exact ⟨_,hc.symm⟩

#print axioms binaryFive_normal_card_dvd

private def exchange (i j : Fin 5) : Equiv.Perm (Fin 5) :=
  Equiv.swap (Equiv.swap 0 i 1) j * Equiv.swap 0 i

private def exchangeMatrix (i j : Fin 5) : BinarySL 5 :=
  ⟨(exchange i j)⁻¹ |>.permMatrix (ZMod 2), by
    rw [Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (exchange i j)⁻¹) with h | h <;>
      rw [h] <;> decide⟩

set_option maxRecDepth 20000 in
private theorem exchange_checks :
    ∀ (i j : Fin 5) (h : i≠j), exchangeMatrix i j * binaryFiveTransvection =
      binaryTransvection ⟨i,j,h,1⟩ * exchangeMatrix i j := by decide +kernel

theorem binaryFive_isSimpleGroup : IsSimpleGroup (BinarySL 5) := by
  letI : Nontrivial (BinarySL 5) := Finite.one_lt_card_iff_nontrivial.mp (by rw [binaryFive_card]; decide)
  refine {eq_bot_or_eq_top_of_normal := ?_}
  intro N hNorm
  by_cases hN : N=⊥
  · exact .inl hN
  right
  have hT := binaryFive_transvection_mem_normal N (binaryFive_normal_card_dvd N hN)
  apply binarySl_eq_top_of_transvections N
  rintro ⟨i,j,hij,c⟩
  have hc : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
  rcases hc c with rfl | rfl
  · have hzero : binaryTransvection ⟨i,j,hij,0⟩ = 1 :=
      Subtype.ext (Matrix.transvection_zero i j)
    rw [hzero]
    exact N.one_mem
  · have h := hNorm.conj_mem binaryFiveTransvection hT (exchangeMatrix i j)
    rwa [exchange_checks i j hij,mul_inv_cancel_right] at h

theorem pslBinaryFive_isSimpleGroup : IsSimpleGroup (PSL(5,ZMod 2)) := by
  letI := binaryFive_isSimpleGroup
  exact (binaryPslEquivSL (by decide : (5:ℕ)≠0)).isSimpleGroup

theorem binaryFive_index_ge_31 (H : Subgroup (PSL(5,ZMod 2))) (hH : H ≠ ⊤) :
    31 ≤ H.index := by
  letI := pslBinaryFive_isSimpleGroup
  have hc : Nat.card (PSL(5,ZMod 2)) = 9999360 :=
    (Nat.card_congr (binaryPslEquivSL (by decide : (5:ℕ)≠0)).toEquiv).trans binaryFive_card
  have hd : 31 ∣ Nat.card (PSL(5,ZMod 2)) := by rw [hc]; decide
  exact (Nat.Prime.dvd_factorial (by decide : Nat.Prime 31)).mp
    (hd.trans (card_dvd_index_factorial_of_simple H hH))

#print axioms binaryFive_isSimpleGroup
#print axioms pslBinaryFive_isSimpleGroup
#print axioms binaryFive_index_ge_31
end HS.AlmostSimple
