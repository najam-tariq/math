module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Witness.QuadOuterBound
public import Witness.QuadAssembly

@[expose] public section

open Equiv

namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

/-- Left addition permutations compose by addition of the translated elements. -/
theorem addLeft_mul_perm {A : Type} [AddGroup A] (a b : A) :
    (Equiv.addLeft a : Equiv.Perm A) * Equiv.addLeft b = Equiv.addLeft (a + b) := by
  ext x
  simp [Equiv.coe_addLeft, add_assoc]

/-- Powers of a left-addition permutation are left addition by a multiple. -/
theorem addLeft_pow_perm {A : Type} [AddGroup A] (a : A) (n : ℕ) :
    (Equiv.addLeft a : Equiv.Perm A) ^ n = Equiv.addLeft (n • a) := by
  induction n with
  | zero =>
      ext x
      simp [Equiv.coe_addLeft]
  | succ n ih =>
      rw [pow_succ, ih, addLeft_mul_perm, succ_nsmul]

/-- Left addition by one on `ZMod n` for `n ≥ 2` is a full cycle. -/
theorem isCycle_addLeft_one {n : ℕ} (hn : 2 ≤ n) :
    (Equiv.addLeft (1 : ZMod n)).IsCycle := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  have h1ne : (1 : ZMod n) ≠ 0 := by
    intro h
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h)
    have hle : n ≤ 1 := Nat.le_of_dvd (by decide) hdvd
    omega
  refine ⟨0, ?_, ?_⟩
  · change (1 : ZMod n) + 0 ≠ 0
    simpa using h1ne
  · intro y _
    refine ⟨(y.val : ℤ), ?_⟩
    rw [zpow_natCast]
    have hp := addLeft_pow_perm (1 : ZMod n) y.val
    rw [hp]
    change (y.val • (1 : ZMod n) + 0) = y
    rw [add_zero, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- The sign of the standard `n`-cycle on `ZMod n`. -/
theorem sign_addLeft_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    Equiv.Perm.sign (Equiv.addLeft (1 : ZMod n)) = (-1 : ℤˣ) ^ (n - 1) := by
  classical
  have h1ne : (1 : ZMod n) ≠ 0 := by
    intro h
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h)
    have hle : n ≤ 1 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hcyc : (Equiv.addLeft (1 : ZMod n)).IsCycle := isCycle_addLeft_one hn
  have hsupp : (Equiv.addLeft (1 : ZMod n)).support.card = n := by
    have huniv : (Equiv.addLeft (1 : ZMod n)).support = Finset.univ := by
      ext x
      rw [Equiv.Perm.mem_support]
      simp only [Equiv.coe_addLeft, Finset.mem_univ, iff_true]
      intro hx
      apply h1ne
      have h2 := congrArg (fun z : ZMod n => z + (-x)) hx
      simpa [add_assoc] using h2
    rw [huniv, Finset.card_univ, ZMod.card]
  rw [Equiv.Perm.IsCycle.sign hcyc, hsupp]
  have hn1 : 1 ≤ n := by omega
  rw [show n = n - 1 + 1 by omega, pow_succ]
  change -((-1 : ℤˣ) ^ (n - 1) * -1) = (-1 : ℤˣ) ^ (n - 1)
  have hmul : (-1 : ℤˣ) ^ (n - 1) * -1 = -((-1 : ℤˣ) ^ (n - 1)) := by rw [mul_neg, mul_one]
  rw [hmul, neg_neg]

/-- The sign of any translation on `ZMod n`. -/
theorem sign_addLeft {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : ZMod n) :
    Equiv.Perm.sign (Equiv.addLeft a) = (-1 : ℤˣ) ^ (a.val * (n - 1)) := by
  have hpow : (Equiv.addLeft (1 : ZMod n) : Equiv.Perm (ZMod n)) ^ a.val =
      Equiv.addLeft a := by
    rw [addLeft_pow_perm]
    congr 1
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [← hpow, map_pow, sign_addLeft_one hn]
  calc ((-1 : ℤˣ) ^ (n - 1)) ^ a.val
      = (-1 : ℤˣ) ^ ((n - 1) * a.val) := (pow_mul (-1 : ℤˣ) (n - 1) a.val).symm
    _ = (-1 : ℤˣ) ^ (a.val * (n - 1)) := by rw [mul_comm]

/-- Squared units are exactly products `v * v`. -/
theorem mem_squaresSub_iff {K : Type} [Field K] {u : Kˣ} :
    u ∈ squaresSub K ↔ ∃ v : Kˣ, v * v = u := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v, Units.ext ?_⟩
    simp [squareHom, pow_two]
  · rintro ⟨v, rfl⟩
    refine ⟨v, Units.ext ?_⟩
    simp [squareHom, pow_two]

/-- In odd characteristic, multiplying by a non-square unit of a finite field is an
odd permutation of the unit group. -/
theorem sign_mulLeft_eq_neg_one_of_nonsquare {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (u : Kˣ) (hu : u ∉ squaresSub K) :
    Equiv.Perm.sign (Equiv.mulLeft u) = -1 := by
  classical
  obtain ⟨p, f, hp, he, hf⟩ := exists_prime_pow_card K
  have hp2 : p ≠ 2 := ne_two_of_two_ne_zero hp he hf h2
  have hpodd : Odd p := by
    have h1 := hp.two_le
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h hp2
    · exact h
  have hQodd : Odd (Nat.card K) := by
    rw [he]
    exact hpodd.pow
  have hqcard : Fintype.card K = Nat.card K := (Nat.card_eq_fintype_card).symm
  have hn2 : 2 ≤ Fintype.card K := by
    have hlt : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    rw [hqcard]
    omega
  have hKeq2 : Fintype.card K ≠ 2 := by
    intro hK2
    have hK2' : Nat.card K = 2 := by rw [← hqcard]; exact hK2
    have h20 : (2 : K) = 0 := two_eq_zero_of_card_eq_two hK2'
    exact h2 h20
  -- units cardinal `n` is even and at least 2
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  let n : ℕ := Fintype.card Kˣ
  have hncard : n = Fintype.card K - 1 := Fintype.card_units K
  have hneven : Even n := by
    rw [hncard]
    obtain ⟨t, ht⟩ := hQodd
    rw [hqcard, ht]
    exact ⟨t, by omega⟩
  have hn2 : 2 ≤ n := by
    rw [hncard]
    omega
  haveI : NeZero n := ⟨by omega⟩
  have hord : orderOf g = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  -- build the cyclic coordinate equivalence
  let k : ZMod n := (IsCyclic.unique_zpow_zmod hg u).choose
  have huval : u = g ^ k.val := (IsCyclic.unique_zpow_zmod hg u).choose_spec.1
  let e : ZMod n ≃ Kˣ :=
    { toFun := fun j => g ^ j.val
      invFun := fun x => (IsCyclic.unique_zpow_zmod hg x).choose
      left_inv := fun j => by
        have hspec := (IsCyclic.unique_zpow_zmod hg (g ^ j.val))
        exact (hspec.choose_spec.2 j rfl).symm
      right_inv := fun x => (IsCyclic.unique_zpow_zmod hg x).choose_spec.1.symm }
  have hsign : Equiv.Perm.sign (Equiv.addLeft k) = Equiv.Perm.sign (Equiv.mulLeft u) := by
    apply Equiv.Perm.sign_eq_sign_of_equiv (Equiv.addLeft k) (Equiv.mulLeft u) e
    intro t
    simp only [e, Equiv.coe_addLeft, Equiv.coe_mulLeft]
    change g ^ (k + t).val = u * g ^ t.val
    rw [huval, ← pow_add]
    apply pow_eq_pow_iff_modEq.mpr
    rw [hord]
    have hval := ZMod.val_add k t
    simp [Nat.ModEq, hval]
  rw [← hsign, sign_addLeft hn2 k]
  have hkodd : Odd k.val := by
    rcases Nat.even_or_odd k.val with hev | ho
    · exfalso
      apply hu
      rw [mem_squaresSub_iff]
      obtain ⟨t, ht⟩ := hev
      refine ⟨g ^ t, ?_⟩
      rw [← pow_add, ← ht]
      exact huval.symm
    · exact ho
  have hn1odd : Odd (n - 1) := by
    obtain ⟨s, hs⟩ := hneven
    refine ⟨s - 1, ?_⟩
    omega
  have hoddprod : Odd (k.val * (n - 1)) := hkodd.mul hn1odd
  exact hoddprod.neg_one_pow

section SigmaSign

/-- A finite set with a fixed-point-free involution has even cardinality. -/
theorem even_card_finset_of_involution {α : Type} [DecidableEq α] :
    ∀ (s : Finset α) (f : α → α), (∀ x ∈ s, f (f x) = x) → (∀ x ∈ s, f x ∈ s) →
      (∀ x ∈ s, f x ≠ x) → Even s.card := by
  classical
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro f hf hm hne
    by_cases hs : s = ∅
    · rw [hs]
      simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      let b := f a
      have hb : b ∈ s := hm a ha
      have hba : b ≠ a := by
        intro h
        exact hne a ha h
      let s' := (s.erase a).erase b
      have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
      have hcard : s.card = s'.card + 2 := by
        have h1 := Finset.card_erase_of_mem (s := s) ha
        have h2 := Finset.card_erase_of_mem (s := s.erase a) hb'
        have hpos : 2 ≤ s.card := by
          have hcard2 : ({a, b} : Finset α).card ≤ s.card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact ha
            · exact hb
          have hdist : ({a, b} : Finset α).card = 2 := by
            rw [Finset.card_pair hba.symm]
          omega
        change (((s.erase a).erase b).card = (s.erase a).card - 1) at h2
        rw [h2, h1]
        omega
      have hs'sub : s' ⊂ s := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          exact hx.2.2
        · intro heq
          have hmem : a ∈ s' := heq ▸ ha
          rw [Finset.mem_erase, Finset.mem_erase] at hmem
          exact hmem.2.1 rfl
      have hf' : ∀ x ∈ s', f (f x) = x := fun x hx => by
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        exact hf x hx.2.2
      have hm' : ∀ x ∈ s', f x ∈ s' := by
        intro x hx
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        obtain ⟨hxb, hxa, hxs⟩ := hx
        have hfx : f x ∈ s := hm x hxs
        have hffx : f (f x) = x := hf x hxs
        have hfb : f b = a := hf a ha
        have hfxA : f x ≠ a := by
          intro h
          apply hxb
          have : f (f x) = f a := by rw [h]
          rw [hffx] at this
          exact this
        have hfxB : f x ≠ b := by
          intro h
          apply hxa
          have : f (f x) = f b := by rw [h]
          rw [hffx, hfb] at this
          exact this
        rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨hfxB, hfxA, hfx⟩
      have hne' : ∀ x ∈ s', f x ≠ x := fun x hx => by
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        exact hne x hx.2.2
      have hih := ih s' hs'sub f hf' hm' hne'
      rw [hcard]
      exact hih.add (by decide : Even 2)

/-- A finite type with a fixed-point-free involution has even cardinality. -/
theorem even_card_of_involution_no_fixed {α : Type} [Fintype α] (f : α → α)
    (hf : Function.Involutive f) (hne : ∀ x, f x ≠ x) : Even (Fintype.card α) := by
  classical
  have h := even_card_finset_of_involution (Finset.univ : Finset α) f
    (fun x _ => hf x) (fun x _ => Finset.mem_univ _) (fun x _ => hne x)
  simpa using h

/-- The sign of a fibre-wise family of permutations on a sigma type is the
product of the fibre signs. -/
theorem sign_sigmaCongrRight {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (σ : ∀ i, Equiv.Perm (β i)) :
    Equiv.Perm.sign (Equiv.sigmaCongrRight σ) = ∏ i, Equiv.Perm.sign (σ i) := by
  classical
  let P : ∀ (ζ : Type) [Fintype ζ], Prop := fun ζ _ =>
    ∀ [DecidableEq ζ] {β : ζ → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
      (σ : ∀ i, Equiv.Perm (β i)),
      Equiv.Perm.sign (Equiv.sigmaCongrRight σ) = ∏ i, Equiv.Perm.sign (σ i)
  have hP : P ι := by
    apply Fintype.induction_empty_option (P := P)
    · intro α ζ _ e hα
      intro _instDζ β instF instD σ
      letI : Fintype α := Fintype.ofEquiv ζ e.symm
      letI : DecidableEq α := Classical.decEq α
      let βa : α → Type := fun a => β (e a)
      letI : ∀ a, Fintype (βa a) := fun a => instF (e a)
      letI : ∀ a, DecidableEq (βa a) := fun a => instD (e a)
      let σa : ∀ a, Equiv.Perm (βa a) := fun a => σ (e a)
      have h := hα (β := βa) (σ := σa)
      let ee : (Σ a : α, βa a) ≃ (Σ b : ζ, β b) := Equiv.sigmaCongrLeft e
      have heq : ∀ x : Σ a : α, βa a,
          ee (Equiv.sigmaCongrRight σa x) = Equiv.sigmaCongrRight σ (ee x) := by
        rintro ⟨a, b⟩
        rfl
      have hs := Equiv.Perm.sign_eq_sign_of_equiv
        (Equiv.sigmaCongrRight σa) (Equiv.sigmaCongrRight σ) ee heq
      rw [← hs, h]
      rw [← Fintype.prod_equiv e (fun a => Equiv.Perm.sign (σa a))
        (fun b => Equiv.Perm.sign (σ b)) (fun a => rfl)]
    · intro _instD β instF instD σ
      have h1 : Equiv.sigmaCongrRight σ = 1 := by
        apply Equiv.ext
        rintro ⟨i, b⟩
        cases i
      rw [h1, Equiv.Perm.sign_one]
      simp
    · intro α _ hα
      intro _instD β instF instD σ
      letI : DecidableEq α := Classical.decEq α
      let e : (Σ o : Option α, β o) ≃ β none ⊕ (Σ a : α, β (some a)) :=
        { toFun := fun p =>
            match p with
            | ⟨none, b⟩ => Sum.inl b
            | ⟨some a, b⟩ => Sum.inr ⟨a, b⟩
          invFun := fun s =>
            match s with
            | Sum.inl b => ⟨none, b⟩
            | Sum.inr p => ⟨some p.1, p.2⟩
          left_inv := fun p => by rcases p with ⟨o, b⟩; cases o <;> rfl
          right_inv := fun s => by rcases s with b | ⟨a, b⟩ <;> rfl }
      let σn : Equiv.Perm (β none) := σ none
      let σs : ∀ a : α, Equiv.Perm (β (some a)) := fun a => σ (some a)
      letI : ∀ a, Fintype (β (some a)) := fun a => instF (some a)
      letI : ∀ a, DecidableEq (β (some a)) := fun a => instD (some a)
      have heq : ∀ x : Σ o : Option α, β o,
          e (Equiv.sigmaCongrRight σ x) =
            (Equiv.sumCongr σn (Equiv.sigmaCongrRight σs)) (e x) := by
        rintro ⟨o, b⟩
        cases o <;> rfl
      have hs := Equiv.Perm.sign_eq_sign_of_equiv
        (Equiv.sigmaCongrRight σ) (Equiv.sumCongr σn (Equiv.sigmaCongrRight σs)) e heq
      rw [hs, Equiv.Perm.sign_sumCongr]
      rw [hα (β := fun a => β (some a)) (σ := σs)]
      rw [Fintype.prod_option (fun o => Equiv.Perm.sign (σ o))]
  exact hP (β := β) (σ := σ)

end SigmaSign

#print axioms addLeft_mul_perm
#print axioms addLeft_pow_perm
#print axioms isCycle_addLeft_one
#print axioms sign_addLeft_one
#print axioms sign_addLeft
#print axioms mem_squaresSub_iff
#print axioms sign_mulLeft_eq_neg_one_of_nonsquare
#print axioms even_card_finset_of_involution
#print axioms even_card_of_involution_no_fixed
#print axioms sign_sigmaCongrRight
