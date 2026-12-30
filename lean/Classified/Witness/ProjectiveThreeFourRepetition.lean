module

public import Witness.ProjectiveThreeFourNormalizerCounts
public import Witness.ProjectiveThreeFourDegree
public import Witness.SylowOrderScreen
public import Witness.TableCertificate
public import Witness.SmallQuotients

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple.PSL34

private theorem psl_index_ge_sixteen (H : Subgroup Projective3) (hH : H≠⊤) :
    16≤H.index := by
  letI := FieldRankOne.projective_field_three_isSimpleGroup (K:=K)
  letI : FaithfulSMul Projective3 (Projective3 ⧸ H) :=
    ⟨fun h => cosetAction_injective_of_simple H hH (Equiv.ext h)⟩
  exact degree_ge_sixteen (α:=Projective3 ⧸ H)

set_option maxRecDepth 12000 in
private theorem factor_at_five : (Nat.card Projective3).factorization 5=1 := by
  rw [group_card,show (20160:ℕ)=5*4032 from rfl,
    Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
    Nat.Prime.factorization_self (by decide : Nat.Prime 5),Nat.factorization_eq_zero_of_not_dvd (by decide)]

private theorem factor_at_seven : (Nat.card Projective3).factorization 7=1 := by
  rw [group_card,show (20160:ℕ)=7*2880 from rfl,
    Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
    Nat.Prime.factorization_self (by decide : Nat.Prime 7),Nat.factorization_eq_zero_of_not_dvd (by decide)]

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def fiveSylow : Sylow 5 Projective3 := Sylow.ofCard (cycle A₅) (by
  rw [Nat.card_zpowers,proj_A₅_order,factor_at_five,pow_one])

private def sevenSylow : Sylow 7 Projective3 := Sylow.ofCard (cycle A₇) (by
  rw [Nat.card_zpowers,proj_A₇_order,factor_at_seven,pow_one])

private def fitOrder (p n d : ℕ) : Prop :=
  ¬p∣d ∨ ∃ q∈n.divisors, p∣q ∧ q∣d ∧ (d/q)%p=1%p

private instance (p n d : ℕ) : Decidable (fitOrder p n d) := by unfold fitOrder; infer_instance

private theorem fitOrder_of_constraint (p n d : ℕ) (hn : n≠0)
    (h : p∣d → ∃ q m : ℕ, p∣q ∧ q∣n ∧ m%p=1%p ∧ d=m*q) :
    fitOrder p n d := by
  by_cases hp : p∣d
  · obtain ⟨q,m,hpq,hqn,hm,hd⟩ := h hp
    have hq : 0<q := Nat.pos_of_ne_zero fun hq => hn (hq ▸ hqn |> zero_dvd_iff.mp)
    refine Or.inr ⟨q,Nat.mem_divisors.mpr ⟨hqn,hn⟩,hpq,⟨m,hd.trans (mul_comm _ _)⟩,?_⟩
    rwa [hd,Nat.mul_div_cancel _ hq]
  · exact Or.inl hp

private theorem proper_fit_five (H : Subgroup Projective3) :
    fitOrder 5 10 (Nat.card H) := by
  apply fitOrder_of_constraint 5 10 (Nat.card H) (by decide)
  intro h
  have ht := subgroup_order_constraint_of_sylow factor_at_five fiveSylow H h
  rwa [show (fiveSylow : Subgroup Projective3)=cycle A₅ from Sylow.coe_ofCard _ _,
    normalizer_five_card] at ht

private theorem proper_fit_seven (H : Subgroup Projective3) :
    fitOrder 7 21 (Nat.card H) := by
  apply fitOrder_of_constraint 7 21 (Nat.card H) (by decide)
  intro h
  have ht := subgroup_order_constraint_of_sylow factor_at_seven sevenSylow H h
  rwa [show (sevenSylow : Subgroup Projective3)=cycle A₇ from Sylow.coe_ofCard _ _,
    normalizer_seven_card] at ht

private def factors : List (ℕ×ℕ) := [(2,6),(3,2),(5,1),(7,1)]

private theorem factor_primes : ∀ x∈factors, x.1.Prime := by
  simp [factors]; decide +kernel

def allowed : Finset ℕ :=
  (factorDivisors factors).filter (fun d => d*16≤20160 ∧ fitOrder 5 10 d ∧ fitOrder 7 21 d)

theorem proper_order_mem (H : Subgroup Projective3) (hH : H≠⊤) : Nat.card H∈allowed := by
  apply Finset.mem_filter.mpr
  have hd := H.card_subgroup_dvd_card
  rw [group_card] at hd
  refine ⟨?_,?_,proper_fit_five H,proper_fit_seven H⟩
  · rw [factorDivisors_correct factor_primes]
    exact Nat.mem_divisors.mpr ⟨hd,by decide⟩
  · exact (Nat.mul_le_mul_left _ (psl_index_ge_sixteen H hH)).trans_eq (H.card_mul_index.trans group_card)

private theorem allowed_sum : ∑ d ∈ allowed, d=5033 := by decide +kernel

/-- No maximal subgroup list is needed. Only Burnside's lower bound
on faithful degree and the two actual prime normalizers enter the
mass calculation. -/
theorem extension_of_identification {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* Projective3)
    (hOut : Nat.card (G ⧸ N)∣12) : CosetIndexRepetition G := by
  have hs : Nat.card N=20160 := (Nat.card_congr e.toEquiv).trans group_card
  have hAllowed (H : Subgroup N) (hH : H≠⊤) : Nat.card H∈allowed := by
    rw [←Subgroup.card_map_of_injective (K:=H) (f:=e.toMonoidHom) e.injective]
    apply proper_order_mem
    intro hh
    have he := H.index_map_equiv e
    exact hH (Subgroup.index_eq_one.mp (he.symm.trans (Subgroup.index_eq_one.mpr hh)))
  have hMass := kernelMass_le_order_sum (X:=N) allowed hAllowed
  rw [hs,←Nat.cast_sum,allowed_sum] at hMass
  have hMult : quotientMassBound 12 = 8/3 := by decide +kernel
  have hQ := cosetIndexRepetition_of_card_dvd_twelve hOut
  apply normal_extension N (t := 12) (by decide) hOut hQ
  rw [hMult]
  exact (mul_le_mul_of_nonneg_right hMass (by norm_num)).trans_lt (by norm_num)

theorem actual_repetition : CosetIndexRepetition (PSL(3,FourField)) :=
  extension_of_identification ⊤ (Subgroup.topEquiv.trans actualEquiv.symm) (by
    change (⊤ : Subgroup (PSL(3,FourField))).index∣12
    rw [Subgroup.index_eq_one.mpr rfl]
    exact one_dvd _)

#print axioms proper_order_mem
#print axioms extension_of_identification
#print axioms actual_repetition
end HS.AlmostSimple.PSL34
