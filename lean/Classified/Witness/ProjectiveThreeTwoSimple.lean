module

public import Witness.ProjectiveThreeTwoAction
public import Witness.SimpleOrder168
public import Mathlib.GroupTheory.Sylow

@[expose] public section

open Matrix
open scoped MatrixGroups
namespace HS.AlmostSimple

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def threeTwoA : SLThreeTwo := ⟨!![0,0,1; 0,1,1; 1,1,0],by decide⟩
def threeTwoC : SLThreeTwo := ⟨!![0,0,1; 0,1,1; 1,1,1],by decide⟩

private local instance : DecidableEq SLThreeTwo :=
  inferInstanceAs (DecidableEq {m : Matrix (Fin 3) (Fin 3) (ZMod 2) // m.det = 1})

theorem order_threeTwoA : orderOf threeTwoA = 7 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)
private theorem order_threeTwoA_sq : orderOf (threeTwoA ^ 2) = 7 :=
  orderOf_eq_prime (by decide +kernel) (by decide +kernel)
theorem order_threeTwoC : orderOf threeTwoC = 7 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)
theorem order_threeTwoA_sq_mul_C : orderOf (threeTwoA ^ 2 * threeTwoC) = 3 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)
theorem order_threeTwoA_mul_C : orderOf (threeTwoA * threeTwoC) = 4 :=
  orderOf_eq_prime_pow (p := 2) (n := 1) (by decide +kernel) (by decide +kernel)

private theorem seven_mem_normal (N : Subgroup SLThreeTwo) [N.Normal]
    (hN : 7 ∣ Nat.card N) {x : SLThreeTwo} (hx : orderOf x = 7) : x ∈ N := by
  let f := QuotientGroup.mk' N
  have hQ : ¬7 ∣ Nat.card (SLThreeTwo ⧸ N) := by
    intro hq
    have hd := Nat.mul_dvd_mul hN hq
    change _ ∣ Nat.card N * N.index at hd
    rw [N.card_mul_index,slThreeTwo_card] at hd
    exact (by decide : ¬ ((7*7 : ℕ) ∣ 168)) hd
  have hd := orderOf_map_dvd f x
  rw [hx] at hd
  have ho : orderOf (f x) = 1 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).1 hd with h | h
    · exact h
    · exact (hQ (h ▸ orderOf_dvd_natCard (f x))).elim
  have hm : x ∈ f.ker := orderOf_eq_one_iff.mp ho
  rwa [QuotientGroup.ker_mk'] at hm

private theorem two_distinct_sylow_seven {G : Type*} [Group G] [Finite G]
    {x y : G} (hx : orderOf x = 7) (hy : orderOf y = 7) (hxy : orderOf (x*y) = 3)
    (hcard : Nat.card G = 84) : False := by
  have hP (z : G) (hz : orderOf z = 7) : ∃ P : Sylow 7 G, z ∈ P := by
    obtain ⟨P,hP⟩ := (IsPGroup.of_card (p := 7) (n := 1)
      ((Nat.card_zpowers z).trans (hz.trans (pow_one 7).symm))).exists_le_sylow
    exact ⟨P,hP (Subgroup.mem_zpowers z)⟩
  obtain ⟨P,hxP⟩ := hP x hx
  obtain ⟨Q,hyQ⟩ := hP y hy
  have hcount : Nat.card (Sylow 7 G) = 1 := by
    have hD := P.card_dvd_index
    have hi := P.1.card_mul_index
    rw [hcard] at hi
    have h7 : 7 ∣ Nat.card P.1 := P.dvd_card_of_dvd_card (hcard ▸ (by decide : 7 ∣ 84))
    have h12 : P.1.index ∣ 12 := by
      obtain ⟨k,hk⟩ := h7
      use k
      rw [hk,Nat.mul_assoc] at hi
      have he : 7 * (k * P.1.index) = 7 * 12 := by simpa using hi
      rw [Nat.mul_comm]
      exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) he).symm
    have hD' := hD.trans h12
    have hmod := card_sylow_modEq_one 7 G
    have hone : ∀ n : ℕ, n ≤ 12 → n ∣ 12 → n % 7 = 1 → n = 1 := by
      intro n hn hd hm
      interval_cases n <;> norm_num at *
    exact hone _ (Nat.le_of_dvd (by decide) hD') hD' hmod
  letI : Subsingleton (Sylow 7 G) := (Nat.card_eq_one_iff_unique.mp hcount).1
  have hPQ : P = Q := Subsingleton.elim _ _
  have hm : x*y ∈ P := P.1.mul_mem hxP (by rw [hPQ]; exact hyQ)
  have hd := P.1.orderOf_dvd_natCard hm
  rw [hxy] at hd
  obtain ⟨k,hk⟩ := P.isPGroup.exists_card_eq
  rw [hk] at hd
  exact (by decide : ¬ ((3:ℕ) ∣ 7)) ((Nat.prime_three.dvd_of_dvd_pow hd))

/-- The two explicit order-seven matrices generate the actual matrix group.
Their products of orders three and four force index at most two; at index
two a unique Sylow seven subgroup cannot contain a product of order three. -/
theorem slThreeTwo_subgroup_eq_top (N : Subgroup SLThreeTwo)
    (ha : threeTwoA ∈ N) (hc : threeTwoC ∈ N) : N = ⊤ := by
  have h7 := N.orderOf_dvd_natCard ha
  rw [order_threeTwoA] at h7
  have ha2 := N.pow_mem ha 2
  have h3 := N.orderOf_dvd_natCard (N.mul_mem ha2 hc)
  have h4 := N.orderOf_dvd_natCard (N.mul_mem ha hc)
  rw [order_threeTwoA_sq_mul_C] at h3
  rw [order_threeTwoA_mul_C] at h4
  have hd' : 84 ∣ Nat.card N :=
    (by decide : Nat.Coprime 7 12).mul_dvd_of_dvd_of_dvd h7
      ((by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd h3 h4)
  have hle : Nat.card N ≤ 168 := slThreeTwo_card ▸ Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  obtain ⟨k,hk⟩ := hd'
  have hk' : k = 1 ∨ k = 2 := by
    have hp : 0 < Nat.card N := Nat.card_pos
    omega
  rcases hk' with rfl | rfl
  · have horder (x : SLThreeTwo) (hx : x ∈ N) :
        orderOf (⟨x,hx⟩ : N) = orderOf x :=
      (orderOf_injective N.subtype Subtype.val_injective _).symm
    exact (two_distinct_sylow_seven
      ((horder (threeTwoA^2) ha2).trans order_threeTwoA_sq) ((horder threeTwoC hc).trans order_threeTwoC)
      ((horder (threeTwoA^2*threeTwoC) (N.mul_mem ha2 hc)).trans order_threeTwoA_sq_mul_C)
      (by simpa using hk)).elim
  · apply Subgroup.index_eq_one.mp
    have he := N.card_mul_index
    rw [slThreeTwo_card,hk] at he
    omega

/-- Double transitivity puts a factor seven in every nontrivial normal
subgroup. The quotient then kills both order-seven generators. -/
theorem slThreeTwo_isSimpleGroup : IsSimpleGroup SLThreeTwo := by
  letI : Nontrivial SLThreeTwo := Finite.one_lt_card_iff_nontrivial.mp (by rw [slThreeTwo_card]; decide)
  refine { eq_bot_or_eq_top_of_normal := ?_ }
  intro N hNormal
  by_cases hN : N = ⊥
  · exact .inl hN
  right
  have h7 := slThreeTwo_seven_dvd_card_normal N hN
  exact slThreeTwo_subgroup_eq_top N (seven_mem_normal N h7 order_threeTwoA)
    (seven_mem_normal N h7 order_threeTwoC)

theorem pslThreeTwo_isSimpleGroup : IsSimpleGroup (PSL(3,ZMod 2)) := by
  letI := slThreeTwo_isSimpleGroup
  exact pslThreeTwoEquivSL.isSimpleGroup

/-- The actual projective order-168 socle branch needs no subgroup table.
The application to all almost-simple groups still needs the outer-order bound. -/
theorem pslThreeTwo_extension_of_identification {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(3,ZMod 2))
    (hOut : Nat.card (G ⧸ N) ∣ 2) : CosetIndexRepetition G := by
  letI := pslThreeTwo_isSimpleGroup
  letI := e.isSimpleGroup
  exact extension_of_simple_card_168 N ((Nat.card_congr e.toEquiv).trans pslThreeTwo_card) hOut

theorem pslThreeTwo_cosetIndexRepetition : CosetIndexRepetition (PSL(3,ZMod 2)) :=
  pslThreeTwo_extension_of_identification ⊤ Subgroup.topEquiv (by
    change (⊤ : Subgroup (PSL(3,ZMod 2))).index ∣ 2
    rw [Subgroup.index_eq_one.mpr rfl]
    exact one_dvd _)

#print axioms slThreeTwo_subgroup_eq_top
#print axioms pslThreeTwo_isSimpleGroup
#print axioms pslThreeTwo_extension_of_identification
#print axioms pslThreeTwo_cosetIndexRepetition
end HS.AlmostSimple
