module

public import Witness.ProjectiveThreeThreeAction
public import Witness.SimpleOrder168

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple

private abbrev K := ZMod 3
private abbrev Mat := Matrix (Fin 3) (Fin 3) K

private local instance : DecidableEq SLThreeThree :=
  inferInstanceAs (DecidableEq {m : Mat // m.det = 1})

private def elementary (i j : Fin 3) (h : i ≠ j) (a : K) : SLThreeThree :=
  ⟨Matrix.transvection i j a, (TransvectionStruct.det ⟨i,j,h,a⟩)⟩

private def a0 : SLThreeThree := ⟨!![0,1,1;1,1,1;2,1,0],by decide +kernel⟩
private def a1 : SLThreeThree := ⟨!![1,0,1;0,2,1;1,1,2],by decide +kernel⟩
private def candidate (i : Fin 2) : SLThreeThree := ![a0,a1] i

/-- A kernel-checkable certificate: every elementary matrix is a product
of two elements whose thirteenth powers are the identity. -/
private theorem elementary_factor_checks :
    ∀ (i j : Fin 3) (h : i ≠ j) (c : K), ∃ k : Fin 2,
      (candidate k)^13 = 1 ∧ ((candidate k)^12 * elementary i j h c)^13 = 1 := by
  decide +kernel

private theorem pow_thirteen_mem_normal (N : Subgroup SLThreeThree) [N.Normal]
    (hN : 13 ∣ Nat.card N) {g : SLThreeThree} (hg : g^13 = 1) : g ∈ N := by
  let f := QuotientGroup.mk' N
  have hQ : ¬13 ∣ Nat.card (SLThreeThree ⧸ N) := by
    intro hq
    have hd := Nat.mul_dvd_mul hN hq
    change _ ∣ Nat.card N * N.index at hd
    rw [N.card_mul_index,slThreeThree_card] at hd
    exact (by decide : ¬ ((13*13 : ℕ) ∣ 5616)) hd
  have hd : orderOf (f g) ∣ 13 := orderOf_dvd_of_pow_eq_one (by rw [← map_pow,hg,map_one])
  have ho : orderOf (f g) = 1 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).1 hd with h | h
    · exact h
    · exact (hQ (h ▸ orderOf_dvd_natCard (f g))).elim
  have hm : g ∈ f.ker := orderOf_eq_one_iff.mp ho
  rwa [QuotientGroup.ker_mk'] at hm

private theorem elementary_mem_normal (N : Subgroup SLThreeThree) [N.Normal]
    (hN : 13 ∣ Nat.card N) (i j : Fin 3) (h : i ≠ j) (c : K) : elementary i j h c ∈ N := by
  obtain ⟨k,ha,hb⟩ := elementary_factor_checks i j h c
  have hm := N.mul_mem (pow_thirteen_mem_normal N hN ha) (pow_thirteen_mem_normal N hN hb)
  have e : candidate k * (candidate k ^ 12 * elementary i j h c) = elementary i j h c := by
    rw [← mul_assoc,← pow_succ',show (12:ℕ)+1=13 by decide,ha,one_mul]
  exact e ▸ hm

private def turn (i j : Fin 3) (h : i ≠ j) : SLThreeThree :=
  elementary i j h 1 * elementary j i h.symm (-1) * elementary i j h 1

private def diagonalWord (k : Fin 4) : SLThreeThree :=
  ![1,turn 0 1 (by decide)^2,turn 0 2 (by decide)^2,turn 1 2 (by decide)^2] k

private theorem diagonal_checks :
    ∀ d : Fin 3 → K, (diagonal d).det = 1 →
      ∃ k : Fin 4, (diagonalWord k : Mat) = diagonal d := by
  decide +kernel

private theorem eq_top_of_elementary (N : Subgroup SLThreeThree)
    (he : ∀ (i j : Fin 3) (h : i ≠ j) (a : K), elementary i j h a ∈ N) : N = ⊤ := by
  have ht (i j : Fin 3) (h : i ≠ j) : turn i j h ∈ N :=
    N.mul_mem (N.mul_mem (he i j h 1) (he j i h.symm (-1))) (he i j h 1)
  have hd (k : Fin 4) : diagonalWord k ∈ N := by
    fin_cases k
    · exact N.one_mem
    · exact N.pow_mem (ht 0 1 (by decide)) 2
    · exact N.pow_mem (ht 0 2 (by decide)) 2
    · exact N.pow_mem (ht 1 2 (by decide)) 2
  apply top_unique
  intro g _
  let P (m : Mat) := ∃ u : SLThreeThree, u ∈ N ∧ (u : Mat) = m
  have hm : P g.val := by
    apply Matrix.diagonal_transvection_induction P g.val
    · intro d heq
      obtain ⟨k,hk⟩ := diagonal_checks d (heq.trans g.prop)
      exact ⟨diagonalWord k, hd k, hk⟩
    · intro t
      exact ⟨elementary t.i t.j t.hij t.c, he t.i t.j t.hij t.c, rfl⟩
    · rintro m n ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
      exact ⟨u*v, N.mul_mem hu hv, rfl⟩
  obtain ⟨u,hu,heu⟩ := hm
  exact (Subtype.ext heu : u = g) ▸ hu

/-- A concrete generating pair, with the first generator in companion form. -/
def slThreeThreeSinger : SLThreeThree := ⟨!![0,0,1;1,0,1;0,1,0],by decide +kernel⟩

def slThreeThreeTransvection : SLThreeThree := elementary 0 1 (by decide) 1

theorem slThreeThree_pair_power_relations :
    slThreeThreeSinger^13 = 1 ∧ slThreeThreeSinger ≠ 1 ∧ slThreeThreeTransvection^3 = 1 ∧
    (slThreeThreeSinger^7 * slThreeThreeTransvection)^3 = 1 ∧
    (slThreeThreeSinger^8 * slThreeThreeTransvection)^4 = 1 ∧
    (slThreeThreeSinger^8 * slThreeThreeTransvection)^2 ≠ 1 := by decide +kernel

private def pairLetter (k : Fin 4) : SLThreeThree :=
  ![slThreeThreeSinger,slThreeThreeTransvection,slThreeThreeSinger^12,slThreeThreeTransvection^2] k

private def pairWord (i j : Fin 3) : List (Fin 4) :=
  if i=0 then if j=1 then [1] else [0,1,2,3,0,3,2,1]
  else if i=1 then if j=0 then [0,0,1,2,2,2,1,2,1] else [0,1,2]
  else if j=0 then [0,0,1,2,2] else [2,1,0,1,2,3,0]

private theorem pair_word_checks : ∀ (i j : Fin 3) (h : i≠j),
    ((pairWord i j).map pairLetter).prod = elementary i j h 1 := by decide +kernel

private theorem elementary_coeff_checks : ∀ (i j : Fin 3) (h : i≠j) (a : K),
    (elementary i j h 1)^a.val = elementary i j h a := by decide +kernel

theorem slThreeThree_pair_generates (N : Subgroup SLThreeThree)
    (hA : slThreeThreeSinger ∈ N) (hB : slThreeThreeTransvection ∈ N) : N = ⊤ := by
  have hL (k : Fin 4) : pairLetter k ∈ N := by
    fin_cases k
    · exact hA
    · exact hB
    · exact N.pow_mem hA 12
    · exact N.pow_mem hB 2
  apply eq_top_of_elementary N
  intro i j h a
  have he : elementary i j h 1 ∈ N := by
    rw [← pair_word_checks i j h]
    apply N.list_prod_mem
    intro g hg
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
    exact hL k
  rw [← elementary_coeff_checks i j h a]
  exact N.pow_mem he _

theorem slThreeThree_hom_ext_of_pair {G : Type*} [Group G] (f g : SLThreeThree →* G)
    (hA : f slThreeThreeSinger = g slThreeThreeSinger)
    (hB : f slThreeThreeTransvection = g slThreeThreeTransvection) : f = g := by
  have h := slThreeThree_pair_generates (f.eqLocus g) hA hB
  apply MonoidHom.ext
  intro x
  change x ∈ f.eqLocus g
  rw [h]
  exact Subgroup.mem_top x

theorem slThreeThree_isSimpleGroup : IsSimpleGroup SLThreeThree := by
  letI : Nontrivial SLThreeThree := Finite.one_lt_card_iff_nontrivial.mp (by rw [slThreeThree_card]; decide)
  refine {eq_bot_or_eq_top_of_normal := ?_}
  intro N hnormal
  by_cases hN : N = ⊥
  · exact .inl hN
  · exact .inr (eq_top_of_elementary N (elementary_mem_normal N (slThreeThree_thirteen_dvd_card_normal N hN)))

theorem pslThreeThree_isSimpleGroup : IsSimpleGroup (PSL(3,K)) := by
  letI := slThreeThree_isSimpleGroup
  exact pslThreeThreeEquivSL.isSimpleGroup

theorem pslThreeThree_index_ge_thirteen (H : Subgroup (PSL(3,K))) (hH : H≠⊤) :
    13 ≤ H.index := by
  letI := pslThreeThree_isSimpleGroup
  have hd : 13 ∣ Nat.card (PSL(3,K)) := by rw [pslThreeThree_card]; decide
  exact (Nat.Prime.dvd_factorial (by decide : Nat.Prime 13)).mp
    (hd.trans (card_dvd_index_factorial_of_simple H hH))

theorem pslThreeThree_extension_of_identification {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(3,K))
    (hOut : Nat.card (G ⧸ N) ∣ 2) : CosetIndexRepetition G := by
  letI := pslThreeThree_isSimpleGroup
  letI := e.isSimpleGroup
  have hSize : Nat.card N = 5616 := (Nat.card_congr e.toEquiv).trans pslThreeThree_card
  have hI (H : Subgroup N) (hH : H ≠ ⊤) : 13 ≤ H.index := by
    have hd : 13 ∣ Nat.card N := by rw [hSize]; decide
    exact (Nat.Prime.dvd_factorial (by decide : Nat.Prime 13)).mp
      (hd.trans (card_dvd_index_factorial_of_simple H hH))
  have hMass := kernelMass_le_divisor_tail (X := N) 13 hI
  rw [hSize] at hMass
  have hs : kernelMass N ≤ (2930:ℚ)/5616 := hMass.trans (by decide +kernel)
  have hm : quotientMassBound 2 = 3/2 := by decide +kernel
  have hQ : CosetIndexRepetition (G ⧸ N) :=
    cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two (k := 1) (by simpa using hOut)
  apply normal_extension N (t := 2) (by decide) hOut hQ
  rw [hm]
  exact (mul_le_mul_of_nonneg_right hs (by norm_num)).trans_lt (by norm_num)

theorem pslThreeThree_cosetIndexRepetition : CosetIndexRepetition (PSL(3,K)) :=
  pslThreeThree_extension_of_identification ⊤ Subgroup.topEquiv (by
    change (⊤ : Subgroup (PSL(3,K))).index ∣ 2
    rw [Subgroup.index_eq_one.mpr rfl]
    exact one_dvd _)

#print axioms pslThreeThree_isSimpleGroup
#print axioms slThreeThree_pair_generates
#print axioms slThreeThree_hom_ext_of_pair
#print axioms slThreeThree_pair_power_relations
#print axioms pslThreeThree_index_ge_thirteen
#print axioms pslThreeThree_extension_of_identification
#print axioms pslThreeThree_cosetIndexRepetition

end HS.AlmostSimple
