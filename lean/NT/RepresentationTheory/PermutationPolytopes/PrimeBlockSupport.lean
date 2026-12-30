import NT.RepresentationTheory.PermutationPolytopes.OrbitCost
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace PermutationPolytope

open scoped BigOperators
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (p : I → ℕ)

abbrev PrimeDual := ∀ i, ZMod (p i) × ZMod (p i)

def axis {q : ℕ} (b : Bool) (z : ZMod q) : ZMod q × ZMod q :=
  if b then (0,z) else (z,0)

def primeBlockHom (b : I → Bool) : (∀ i, ZMod (p i)) →+ PrimeDual p where
  toFun z i := axis (b i) (z i)
  map_zero' := by funext i; cases b i <;> rfl
  map_add' := by
    intro r s
    funext i
    change axis (b i) (r i+s i)=axis (b i) (r i)+axis (b i) (s i)
    cases b i <;> simp [axis]

theorem primeBlockHom_injective (b : I → Bool) : Function.Injective (primeBlockHom p b) := by
  intro u v h
  funext i
  have hh := congrFun h i
  change axis (b i) (u i)=axis (b i) (v i) at hh
  cases hb : b i with
  | false => simpa [axis,hb] using congrArg Prod.fst hh
  | true => simpa [axis,hb] using congrArg Prod.snd hh

def primeBlock (b : I → Bool) : AddSubgroup (PrimeDual p) := (primeBlockHom p b).range

def primeMark (b : I → Bool) : PrimeDual p := primeBlockHom p b (fun _ => 1)

def axisAllowed {q : ℕ} (s : ZMod q × ZMod q) : Prop := s.1=0 ∨ s.2=0

def primeAllowed (x : PrimeDual p) : Prop := ∀ i, axisAllowed (x i)

theorem primeAllowed_iff_block (x : PrimeDual p) :
    primeAllowed p x ↔ ∃ b : I → Bool, x∈primeBlock p b := by
  classical
  constructor
  · intro h
    let b : I → Bool := fun i => decide ((x i).2 ≠ 0)
    let z (i : I) := if (x i).2=0 then (x i).1 else (x i).2
    refine ⟨b,⟨z,?_⟩⟩
    funext i
    by_cases h0 : (x i).2=0
    · change axis (b i) (z i)=x i
      exact Prod.ext (by simp [axis,b,z,h0]) (by simp [axis,b,z,h0])
    · have h1 := (h i).resolve_right h0
      change axis (b i) (z i)=x i
      exact Prod.ext (by simp [axis,b,z,h0,h1]) (by simp [axis,b,z,h0])
  · rintro ⟨b,z,rfl⟩ i
    change axisAllowed (axis (b i) (z i))
    cases b i <;> simp [axis,axisAllowed]

theorem primeBlock_card (hp : ∀ i, (p i).Prime) (b : I → Bool) :
    Nat.card (primeBlock p b)=∏ i, p i := by
  letI (i : I) : NeZero (p i) := ⟨(hp i).ne_zero⟩
  rw [show Nat.card (primeBlock p b)=Nat.card (∀ i, ZMod (p i)) from
      Nat.card_congr (Equiv.ofInjective (primeBlockHom p b) (primeBlockHom_injective p b)).symm]
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  simp_rw [ZMod.card]

theorem primeMarks_separated (hp : ∀ i, (p i).Prime) (T : AddSubgroup (PrimeDual p))
    (hT : ∀ v∈T, primeAllowed p v) (b c : I → Bool)
    (hb : primeMark p b∈T) (hc : primeMark p c∈T) : b=c := by
  funext i
  letI : Fact ((p i).Prime) := ⟨hp i⟩
  have h := hT _ (T.add_mem hb hc) i
  change axisAllowed (axis (b i) (1:ZMod (p i)) + axis (c i) 1) at h
  cases h₁ : b i <;> cases h₂ : c i <;> simp_all [axis,axisAllowed]

private theorem other_primes_mul_ne_zero (hp : ∀ i, (p i).Prime)
    (hi : Function.Injective p) (i : I) :
    ((∏ j ∈ (univ : Finset I).erase i, p j : ℕ) : ZMod (p i)) ≠ 0 := by
  rw [ne_eq,ZMod.natCast_eq_zero_iff]
  apply (hp i).prime.not_dvd_finset_prod
  intro j hj hd
  exact (mem_erase.mp hj).1 (hi ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp hd)).symm

/-- Any subgroup containing the marked character contains the full block.
Multiplying by the product of all other primes isolates one coordinate. -/
theorem primeBlock_le_of_mark (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (T : AddSubgroup (PrimeDual p)) (b : I → Bool) (h : primeMark p b∈T) :
    primeBlock p b≤T := by
  rintro _ ⟨z,rfl⟩
  have hsingle (i : I) : Pi.single i (axis (b i) (z i)) ∈ T := by
    let M := ∏ j ∈ (univ : Finset I).erase i, p j
    letI : Fact ((p i).Prime) := ⟨hp i⟩
    let t := ((M:ZMod (p i))⁻¹*z i).val
    have he : (M*t) • primeMark p b=Pi.single i (axis (b i) (z i)) := by
      funext j
      by_cases hj : j=i
      · subst j
        rw [Pi.single_eq_same]
        have hc : ((M*t:ℕ):ZMod (p i))=z i := by
          rw [Nat.cast_mul]
          change (M:ZMod (p i))*((((M:ZMod (p i))⁻¹*z i).val:ℕ):ZMod (p i))=z i
          rw [ZMod.natCast_zmod_val,← mul_assoc,mul_inv_cancel₀ (other_primes_mul_ne_zero p hp hi i),
            one_mul]
        change (M*t) • axis (b i) (1 : ZMod (p i))=axis (b i) (z i)
        cases b i <;> apply Prod.ext <;> simp [axis,Prod.smul_fst,Prod.smul_snd,nsmul_eq_mul,hc]
      · rw [Pi.single_eq_of_ne hj]
        have hdiv : p j∣M := Finset.dvd_prod_of_mem p (mem_erase.mpr ⟨hj,mem_univ _⟩)
        have hz : ((M*t:ℕ):ZMod (p j))=0 := by
          rw [ZMod.natCast_eq_zero_iff]
          exact hdiv.trans (Nat.dvd_mul_right _ _)
        change (M*t) • axis (b j) (1:ZMod (p j))=0
        cases b j <;> apply Prod.ext <;> simp [axis,Prod.smul_fst,Prod.smul_snd,nsmul_eq_mul,hz]
    exact he ▸ T.nsmul_mem h (M*t)
  have he : (∑ i, Pi.single i (axis (b i) (z i))) = primeBlockHom p b z := by
    funext i
    simp [Finset.sum_apply,primeBlockHom]
  exact he ▸ T.sum_mem (fun i _ => hsingle i)

theorem primeMarked_orbit_degree (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    {J : Type*} [Fintype J] (T : J → AddSubgroup (PrimeDual p))
    (hT : ∀ v, primeAllowed p v ↔ ∃ j, v∈T j) :
    Fintype.card (I → Bool)*(∏ i, p i)≤∑ j, Nat.card (T j) := by
  letI (i : I) : NeZero (p i) := ⟨(hp i).ne_zero⟩
  have hc (b : I → Bool) : ∃ j, primeMark p b∈T j :=
    (hT _).mp ((primeAllowed_iff_block p _).mpr ⟨b,⟨fun _ => 1,rfl⟩⟩)
  have hs (j : J) (b c : I → Bool) (hb : primeMark p b∈T j) (hc' : primeMark p c∈T j) :
      b=c :=
    primeMarks_separated p hp (T j) (fun v hv => (hT v).mpr ⟨j,hv⟩) b c hb hc'
  have hcost (j : J) (b : I → Bool) (hb : primeMark p b∈T j) : (∏ i, p i)≤Nat.card (T j) := by
    rw [← primeBlock_card p hp b]
    exact Nat.card_le_card_of_injective (AddSubgroup.inclusion (primeBlock_le_of_mark p hp hi _ _ hb))
      (AddSubgroup.inclusion_injective _)
  exact marked_support_cost (primeMark p) (fun j => (T j : Set (PrimeDual p)))
      (fun j => Nat.card (T j)) (∏ i, p i) hc hs hcost

#print axioms primeAllowed_iff_block
#print axioms primeMarked_orbit_degree

end PermutationPolytope
