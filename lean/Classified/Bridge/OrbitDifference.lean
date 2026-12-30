module

public import Mathlib
public import Witness.SimpleCosetIndex

public section
namespace HS.Classified
open MulAction Finset Function Equiv
open scoped Pointwise

/-!
Let A and Z commute, and let any nonidentity element of A be conjugate to
each of its translates by Z. Subtract the two orbit-counting formulas,
on A and on A × Z. Off the identity coset the summands cancel. The
remaining loss of fixed points is divisible by |A||Z|.
-/
namespace OrbitDifference

variable {S A Z : Type} [Group S] [Group A] [Group Z]
variable (X : Type) [Finite X] [MulAction S X]

noncomputable def fixed (s : S) : ℕ := (fixedBy X s).ncard
noncomputable def loss (s : S) : ℕ := Nat.card X - fixed X s

theorem fixed_conj {s t : S} (h : IsConj s t) : fixed X s = fixed X t := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  rw [fixed,fixed,← smul_fixedBy, Set.ncard_smul_set]

theorem fixed_le (s : S) : fixed X s ≤ Nat.card X := Set.ncard_le_card _

@[simp] theorem fixed_one : fixed X (1:S) = Nat.card X := by
  rw [fixed, show fixedBy X (1:S) = Set.univ by ext x; simp [mem_fixedBy], Set.ncard_univ]

theorem mass [Fintype A] (u : A →* S) : Nat.card A ∣ ∑ a, fixed X (u a) := by
  classical
  letI : MulAction A X := MulAction.compHom X u
  letI (a : A) : Fintype (fixedBy X a) := Fintype.ofFinite _
  letI : Fintype (orbitRel.Quotient A X) := Fintype.ofFinite _
  refine Dvd.intro_left (Fintype.card (orbitRel.Quotient A X)) ?_
  rw [Nat.card_eq_fintype_card,← sum_card_fixedBy_eq_card_orbits_mul_card_group A X]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rfl

structure Slice (A Z S : Type) [Group A] [Group Z] [Group S] where
  u : A →* S
  v : Z →* S
  mix : ∀ a z, Commute (u a) (v z)
  shift : ∀ a, a ≠ 1 → ∀ z, IsConj (u a) (u a * v z)

variable (s : Slice A Z S)

def pair : A × Z →* S where
  toFun az := s.u az.1 * s.v az.2
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul]
    rw [mul_assoc, ←mul_assoc (s.u y.1), (s.mix y.1 x.2).eq]
    simp only [mul_assoc]

#print axioms mass

variable [Fintype A] [Fintype Z]

theorem total_loss :
    Nat.card A * Nat.card Z ∣ ∑ z, loss X (s.v z) := by
  classical
  have he (a : A) :
      fixed X (s.u a) * Nat.card Z =
        (∑ z, fixed X (s.u a * s.v z)) + if a=1 then ∑ z, loss X (s.v z) else 0 := by
    by_cases ha : a = 1
    · subst a
      rw [if_pos rfl, map_one, fixed_one, ← Finset.sum_add_distrib]
      simp only [one_mul,loss, Nat.add_sub_of_le (fixed_le X _), sum_const,
        card_univ, smul_eq_mul,Nat.card_eq_fintype_card,mul_comm]
    · simp only [if_neg ha,add_zero,← fixed_conj X (s.shift a ha _),sum_const,card_univ,
        smul_eq_mul,Nat.card_eq_fintype_card,mul_comm]
  have ht := Finset.sum_congr (s₁:=univ) rfl (fun a _ => he a)
  rw [← sum_mul, sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)] at ht
  have hm := mass X (pair s)
  rw [Nat.card_prod, Fintype.sum_prod_type] at hm
  have hm' := Nat.mul_dvd_mul (mass X s.u) (dvd_refl (Nat.card Z))
  rw [ht] at hm'
  exact (Nat.dvd_add_right hm).mp hm'

theorem loss_pos [FaithfulSMul S X] (x : S) (hx : x ≠ 1) : 0 < loss X x := by
  have hf : fixedBy X x ≠ Set.univ := by
    intro h
    apply hx
    refine FaithfulSMul.eq_of_smul_eq_smul (fun y : X => ?_)
    rw [one_smul]
    exact show y ∈ fixedBy X x from h.symm ▸ Set.mem_univ y
  have ht := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hf)
  rw [Set.ncard_univ] at ht
  exact Nat.sub_pos_of_lt ht

#print axioms total_loss
#print axioms loss_pos


@[simp] theorem loss_one : loss X (1:S) = 0 := by simp [loss]

theorem total_upper : (∑ z, loss X (s.v z)) ≤ (Nat.card Z - 1) * Nat.card X := by
  classical
  rw [← sum_erase_add _ _ (mem_univ (1:Z)),map_one,loss_one,add_zero]
  refine (sum_le_sum (fun z _ => show loss X (s.v z) ≤ Nat.card X from Nat.sub_le _ _)).trans_eq ?_
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,smul_eq_mul,← Nat.card_eq_fintype_card]

theorem total_pos [FaithfulSMul S X] (h : ∃ z, s.v z ≠ 1) :
    0 < ∑ z, loss X (s.v z) := by
  obtain ⟨z,hz⟩ := h
  exact (loss_pos X _ hz).trans_le (single_le_sum (f:=fun z => loss X (s.v z))
    (fun _ _ => Nat.zero_le _) (mem_univ z))

theorem plain [FaithfulSMul S X] (h : ∃ z, s.v z ≠ 1) : Nat.card A ≤ Nat.card X := by
  have hm := (Nat.le_of_dvd (total_pos X s h) (total_loss X s)).trans (total_upper X s)
  rw [mul_comm (Nat.card A)] at hm
  exact Nat.le_of_mul_le_mul_left (hm.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))) Nat.card_pos

theorem scaled [FaithfulSMul S X] [Nontrivial Z] (h : ∃ z, s.v z ≠ 1)
    (co : Nat.Coprime (Nat.card A * Nat.card Z) (Nat.card Z - 1))
    {d : ℕ} (hd : 0 < d)
    (hv : Nat.card Z - 1 ∣ d * ∑ z, loss X (s.v z)) :
    Nat.card A * Nat.card Z ≤ d * Nat.card X := by
  have hh := co.symm.mul_dvd_of_dvd_of_dvd hv (dvd_mul_of_dvd_right (total_loss X s) d)
  have hp := Nat.le_of_dvd (Nat.mul_pos hd (total_pos X s h)) hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt (show 1 < Nat.card Z from Finite.one_lt_card))
  exact hp.trans ((Nat.mul_le_mul_left d (total_upper X s)).trans_eq (mul_left_comm _ _ _))

#print axioms plain
#print axioms scaled

theorem uniform [FaithfulSMul S X] [Nontrivial Z] (h : ∃ z, s.v z ≠ 1)
    (co : Nat.Coprime (Nat.card A * Nat.card Z) (Nat.card Z - 1))
    (conj : ∀ i j, i ≠ 1 → j ≠ 1 → IsConj (s.v i) (s.v j)) :
    Nat.card A * Nat.card Z ≤ Nat.card X := by
  classical
  obtain ⟨t,ht⟩ := exists_ne (1 : Z)
  refine (scaled X s h co (d:=1) (by decide) ?_).trans_eq (one_mul _)
  rw [one_mul,← sum_erase_add _ _ (mem_univ (1 : Z)),map_one,loss_one,add_zero]
  have hh (z) (hz : z ∈ univ.erase (1 : Z)) : loss X (s.v z) = loss X (s.v t) := by
    rw [loss,loss,fixed_conj X (conj z t (ne_of_mem_erase hz) ht)]
  rw [sum_congr rfl hh, sum_const, card_erase_of_mem (mem_univ _),card_univ,
    smul_eq_mul,←Nat.card_eq_fintype_card]
  exact dvd_mul_right _ _

#print axioms uniform

end OrbitDifference
end HS.Classified
