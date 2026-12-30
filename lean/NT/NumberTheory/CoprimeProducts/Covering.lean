import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace McNewSetty

open Finset
open scoped BigOperators

/-- A residue class of modulus d, regarded as a subset of the ambient
residues modulo n. The modulus must divide n. -/
def residueFiber {n d : ℕ} [NeZero n] (h : d ∣ n) (r : ZMod d) : Finset (ZMod n) :=
  univ.filter fun x => ZMod.castHom h (ZMod d) x = r

@[simp] theorem mem_residueFiber {n d : ℕ} [NeZero n] (h : d ∣ n) (r : ZMod d) (x : ZMod n) :
    x ∈ residueFiber h r ↔ ZMod.castHom h (ZMod d) x=r := by
  simp [residueFiber]

theorem residueFiber_card_mul {n d : ℕ} [NeZero n] [NeZero d]
    (h : d ∣ n) (r : ZMod d) : (residueFiber h r).card*d=n := by
  classical
  let f := (ZMod.castHom h (ZMod d)).toAddMonoidHom
  have hf : Function.Surjective f := ZMod.castHom_surjective h
  have he (y : ZMod d) :
      Fintype.card {x : ZMod n // f x=y}=(residueFiber h r).card := by
    have e : {x : ZMod n // f x=y} ≃ {x : ZMod n // x ∈ residueFiber h r} :=
      (AddMonoidHom.fiberEquivOfSurjective hf y r).trans
        (Equiv.subtypeEquivRight fun x => (mem_residueFiber h r x).symm)
    rw [Fintype.card_congr e, Fintype.card_coe]
  have hh := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  simp only [Fintype.card_sigma,he,sum_const,ZMod.card,nsmul_eq_mul] at hh
  simpa [mul_comm] using hh

theorem residueFiber_card {n d : ℕ} [NeZero n] [NeZero d]
    (h : d ∣ n) (r : ZMod d) : (residueFiber h r).card=n/d := by
  have hd : 0<d := NeZero.pos d
  conv_rhs => rw [← residueFiber_card_mul h r,Nat.mul_div_cancel _ hd]

/-- When the moduli form a divisibility chain, an intersecting finer
class is contained in the coarser one. -/
theorem residueFiber_subset_of_inter {n d e : ℕ} [NeZero n]
    (h : d ∣ e) (k : e ∣ n) (a : ZMod d) (b : ZMod e)
    (hit : ∃ x, x ∈ residueFiber (h.trans k) a ∧ x ∈ residueFiber k b) :
    residueFiber k b ⊆ residueFiber (h.trans k) a := by
  obtain ⟨z,hz,hz'⟩ := hit
  simp only [mem_residueFiber] at hz hz'
  intro x hx
  simp only [mem_residueFiber] at hx ⊢
  have hc (y : ZMod n) :
      ZMod.castHom (h.trans k) (ZMod d) y =
        ZMod.castHom h (ZMod d) (ZMod.castHom k (ZMod e) y) := by
    exact DFunLike.congr_fun (ZMod.castHom_comp h k).symm y
  rw [hc] at hz ⊢
  rw [hx,← hz',hz]

/-- All eligible moduli, one per divisor of n other than 1. -/
def activeDivisors (n : ℕ) : Finset ℕ := n.divisors.erase 1

@[simp] theorem mem_activeDivisors_iff {n d : ℕ} :
    d ∈ activeDivisors n ↔ d≠1 ∧ d∣n ∧ n≠0 := by
  simp [activeDivisors,Nat.mem_divisors]

abbrev ActiveDivisor (n : ℕ) := {d : ℕ // d ∈ activeDivisors n}

theorem ActiveDivisor.dvd {n : ℕ} (d : ActiveDivisor n) : d.val∣n :=
  (mem_activeDivisors_iff.mp d.property).2.1

/-- A class can be specified by any ambient residue which projects to its
representative. Using representatives in ZMod n makes the search space
finite without changing the maximization problem. -/
abbrev CoverSystem (n : ℕ) := ActiveDivisor n → ZMod n

def chosenFiber {n : ℕ} [NeZero n] (d : ActiveDivisor n) (x : ZMod n) : Finset (ZMod n) :=
  residueFiber d.dvd (ZMod.castHom d.dvd (ZMod d.val) x)

noncomputable def cover {n : ℕ} [NeZero n] (a : CoverSystem n) : Finset (ZMod n) :=
  univ.biUnion fun d => chosenFiber d (a d)

@[simp] theorem mem_cover {n : ℕ} [NeZero n] (a : CoverSystem n) (x : ZMod n) :
    x ∈ cover a ↔ ∃ d : ActiveDivisor n, x ∈ chosenFiber d (a d) := by
  classical
  simp [cover]

/-- Maximum number of covered residues in the source's convention. -/
noncomputable def coveringNumber (n : ℕ) [NeZero n] : ℕ := by
  classical
  exact (univ : Finset (CoverSystem n)).sup fun a => (cover a).card

theorem cover_card_le_coveringNumber {n : ℕ} [NeZero n] (a : CoverSystem n) :
    (cover a).card≤coveringNumber n := by
  classical
  exact le_sup (f:=fun b : CoverSystem n => (cover b).card) (mem_univ a)

theorem coveringNumber_le {n M : ℕ} [NeZero n]
    (h : ∀ a : CoverSystem n, (cover a).card≤M) : coveringNumber n≤M := by
  classical
  exact Finset.sup_le (fun a _ => h a)

noncomputable def optionalCover {n : ℕ} [NeZero n] (a : ActiveDivisor n → Option (ZMod n)) :
    Finset (ZMod n) := univ.biUnion fun d => (a d).elim ∅ (chosenFiber d)

/-- Filling the omitted moduli cannot reduce coverage, so searching over
total choices is equivalent to allowing at most one class per modulus. -/
theorem optionalCover_subset_total {n : ℕ} [NeZero n]
    (a : ActiveDivisor n → Option (ZMod n)) :
    optionalCover a ⊆ cover (fun d => (a d).getD 0) := by
  classical
  intro x hx
  obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp hx
  apply (mem_cover _ _).mpr
  refine ⟨d,?_⟩
  cases he : a d with
  | none => simp [he] at hd
  | some y => simpa [he] using hd

theorem coveringNumber_one : coveringNumber 1=0 := by
  apply Nat.eq_zero_of_le_zero
  apply coveringNumber_le
  intro a
  apply Nat.le_of_eq
  suffices cover a=∅ by simp [this]
  ext x
  simp only [mem_cover,notMem_empty,iff_false]
  rintro ⟨d,_⟩
  have hd := (mem_activeDivisors_iff.mp d.property)
  exact hd.1 (Nat.dvd_one.mp hd.2.1)

#print axioms residueFiber_card
#print axioms residueFiber_subset_of_inter
#print axioms optionalCover_subset_total

end McNewSetty
