import Mathlib

open Finset Complex
open scoped BigOperators ComplexConjugate

namespace AKLT.SpinCasimir

/-- Standard product basis of finitely many spin-half factors.
The Boolean true label is the down-spin basis vector. -/
abbrev Word (ι : Type*) := ι → Bool
abbrev Amplitude (ι : Type*) := Word ι → ℂ

variable {ι : Type*} [DecidableEq ι]

def flip (i : ι) (w : Word ι) : Word ι := Function.update w i (!w i)

def exchange (i j : ι) (w : Word ι) : Word ι := w ∘ Equiv.swap i j

def pauliZSign (b : Bool) : ℂ := if b then -1 else 1

/-- The usual three Pauli matrices, acting in the product basis. -/
def sx (i : ι) (ψ : Amplitude ι) (w : Word ι) : ℂ := ψ (flip i w)
def sy (i : ι) (ψ : Amplitude ι) (w : Word ι) : ℂ :=
  (-I) * pauliZSign (w i) * ψ (flip i w)
def sz (i : ι) (ψ : Amplitude ι) (w : Word ι) : ℂ :=
  pauliZSign (w i) * ψ w

@[simp] theorem flip_apply_self (i : ι) (w : Word ι) : flip i w i = !w i := by simp [flip]

@[simp] theorem flip_apply_ne {i j : ι} (h : i ≠ j) (w : Word ι) : flip j w i = w i := by
  simp [flip,h]

@[simp] theorem flip_flip (i : ι) (w : Word ι) : flip i (flip i w) = w := by
  funext k
  by_cases h : k=i <;> simp [flip,h]

theorem exchange_flip_flip {i j : ι} (h : i ≠ j) (w : Word ι) (hw : w i ≠ w j) :
    exchange i j w = flip j (flip i w) := by
  have hwi : (!(w i)) = w j := by cases h₁ : w i <;> cases h₂ : w j <;> simp_all
  have hwj : (!(w j)) = w i := by cases h₁ : w i <;> cases h₂ : w j <;> simp_all
  funext k
  by_cases hi : k=i
  · subst k
    simp [exchange,h,hwi]
  · by_cases hj : k=j
    · subst k
      simp [exchange,hi,hwj]
    · simp [exchange,hi,hj,Equiv.swap_apply_of_ne_of_ne]

theorem exchange_eq_self_of_same {i j : ι} (w : Word ι) (h : w i=w j) :
    exchange i j w = w := by
  funext k
  by_cases hi : k=i
  · subst k
    simp [exchange,h]
  · by_cases hj : k=j
    · subst k
      simp [exchange,← h]
    · simp [exchange,hi,hj,Equiv.swap_apply_of_ne_of_ne]

/-- On different slots, σ_i·σ_j = 2 P_ij - I.  This is the
entire two-qubit Pauli calculation, with spectator bits unchanged. -/
theorem pauli_dot_exchange {i j : ι} (h : i ≠ j) (ψ : Amplitude ι) (w : Word ι) :
    sx i (sx j ψ) w + sy i (sy j ψ) w + sz i (sz j ψ) w =
      2*ψ (exchange i j w)-ψ w := by
  simp only [sx,sy,sz,flip_apply_ne h.symm]
  by_cases hw : w i = w j
  · rw [exchange_eq_self_of_same w hw,hw]
    cases w j <;> simp [pauliZSign] <;> ring_nf <;> simp [I_sq]
  · rw [exchange_flip_flip h w hw]
    cases h₁ : w i <;> cases h₂ : w j <;> simp_all [pauliZSign] <;> ring_nf <;> simp [I_sq] <;> ring

theorem pauli_dot_self (i : ι) (ψ : Amplitude ι) (w : Word ι) :
    sx i (sx i ψ) w + sy i (sy i ψ) w + sz i (sz i ψ) w = 3*ψ w := by
  simp only [sx,sy,sz,flip_apply_self,flip_flip]
  cases w i <;> simp [pauliZSign] <;> ring_nf <;> simp [I_sq] <;> ring

variable [Fintype ι]

/-- Four times the total spin Casimir: each spin-half generator is
one half its Pauli matrix. -/
noncomputable def fourCasimir (ψ : Amplitude ι) (w : Word ι) : ℂ :=
  ∑ i, ∑ j, (sx i (sx j ψ) w + sy i (sy j ψ) w + sz i (sz j ψ) w)

def maximumCasimir (ι : Type*) [Fintype ι] : ℂ :=
  (Fintype.card ι : ℂ)*((Fintype.card ι : ℂ)+2)

/-- The top-spin deficit is twice the sum of all ordered swap
deficits. The formula includes the diagonal, whose swap is the identity. -/
theorem casimir_exchange_deficit (ψ : Amplitude ι) (w : Word ι) :
    maximumCasimir ι * ψ w-fourCasimir ψ w =
      2*∑ i, ∑ j, (ψ w-ψ (exchange i j w)) := by
  have hs (i j : ι) :
      sx i (sx j ψ) w + sy i (sy j ψ) w + sz i (sz j ψ) w =
        (ψ w-2*(ψ w-ψ (exchange i j w))) + (if i=j then 2*ψ w else 0) := by
    by_cases h : i=j
    · subst j
      simp [pauli_dot_self,exchange]
      ring
    · simp [h,pauli_dot_exchange h]
      ring
  unfold fourCasimir maximumCasimir
  simp_rw [hs,sum_add_distrib,sum_sub_distrib,←mul_sum]
  simp [nsmul_eq_mul]
  ring

omit [Fintype ι] in
theorem exchange_exchange (i j : ι) (w : Word ι) :
    exchange i j (exchange i j w) = w := by
  funext k
  simp [exchange]

omit [Fintype ι] in
def exchangeEquiv (i j : ι) : Word ι ≃ Word ι :=
  ⟨exchange i j,exchange i j,exchange_exchange i j,exchange_exchange i j⟩

private theorem re_exchange_pair (a b : ℂ) :
    2*(conj a*(a-b)).re = normSq (a-b)+normSq a-normSq b := by
  simp only [normSq_apply,sub_re,sub_im,mul_re,conj_re,conj_im]
  ring

private theorem exchange_energy (i j : ι) (ψ : Amplitude ι) :
    (∑ w, 2*(conj (ψ w)*(ψ w-ψ (exchange i j w))).re) =
      ∑ w, normSq (ψ w-ψ (exchange i j w)) := by
  have hs : (∑ w, normSq (ψ (exchange i j w))) = ∑ w, normSq (ψ w) :=
    (exchangeEquiv i j).sum_comp (fun w => normSq (ψ w))
  simp_rw [re_exchange_pair,sum_sub_distrib,sum_add_distrib,hs]
  ring

/-- The total-spin deficit has a nonnegative quadratic form, exactly
the sum of squared amplitude differences under exchanges. -/
theorem casimir_deficit_energy (ψ : Amplitude ι) :
    (∑ w, (conj (ψ w)*(maximumCasimir ι*ψ w-fourCasimir ψ w)).re) =
      ∑ i, ∑ j, ∑ w, normSq (ψ w-ψ (exchange i j w)) := by
  have hw (w : Word ι) :
      (conj (ψ w)*(maximumCasimir ι*ψ w-fourCasimir ψ w)).re =
        ∑ i, ∑ j, 2*(conj (ψ w)*(ψ w-ψ (exchange i j w))).re := by
    simp only [casimir_exchange_deficit,two_mul,mul_add,add_re,mul_sum,Complex.re_sum]
  simp_rw [hw]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun j _ => exchange_energy i j ψ)

/-- The eigenspace at squared spin n(n+2)/4 is precisely the common
fixed space of the transpositions of the spin-half factors. -/
theorem maximum_sector_iff (ψ : Amplitude ι) :
    (∀ w, fourCasimir ψ w = maximumCasimir ι*ψ w) ↔
      ∀ i j w, ψ (exchange i j w) = ψ w := by
  constructor
  · intro h i j w
    have he := casimir_deficit_energy ψ
    have hz : (∑ i, ∑ j, ∑ w, normSq (ψ w-ψ (exchange i j w))) = 0 := by
      simpa only [h,sub_self,mul_zero,zero_re,sum_const_zero] using he.symm
    have h₁ : (∑ j, ∑ w, normSq (ψ w-ψ (exchange i j w))) = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg (fun _ _ =>
        sum_nonneg (fun _ _ => normSq_nonneg _)))).mp hz i (mem_univ _)
    have h₂ : (∑ w, normSq (ψ w-ψ (exchange i j w))) = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg (fun _ _ => normSq_nonneg _))).mp h₁ j
        (mem_univ _)
    have h₃ : normSq (ψ w-ψ (exchange i j w)) = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => normSq_nonneg _)).mp h₂ w (mem_univ _)
    exact (sub_eq_zero.mp (normSq_eq_zero.mp h₃)).symm
  · intro h w
    exact (sub_eq_zero.mp (by simp [casimir_exchange_deficit,h])).symm

theorem constant_maximum_state (c : ℂ) :
    ∀ w : Word ι, fourCasimir (fun _ => c) w = maximumCasimir ι*c :=
  (maximum_sector_iff _).mpr (by simp)

/-- No nonzero eigenvector has a real part of its eigenvalue above
the maximum Casimir value. The constant state attains this value. -/
theorem eigenvalue_re_le_maximum (ψ : Amplitude ι) (hψ : ψ ≠ 0) {ell : ℂ}
    (hEig : ∀ w, fourCasimir ψ w = ell*ψ w) : ell.re ≤ (maximumCasimir ι).re := by
  classical
  have hEnergy := casimir_deficit_energy ψ
  have hpos : 0 ≤ ∑ i, ∑ j, ∑ w, normSq (ψ w-ψ (exchange i j w)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _
  have he (w : Word ι) :
    (conj (ψ w)*(maximumCasimir ι*ψ w-fourCasimir ψ w)).re =
        ((maximumCasimir ι).re-ell.re)*normSq (ψ w) := by
    rw [hEig,←sub_mul]
    rw [show conj (ψ w)*((maximumCasimir ι-ell)*ψ w) =
      (maximumCasimir ι-ell)*(ψ w*conj (ψ w)) by ring]
    simp only [Complex.mul_conj,Complex.mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,sub_re]
  simp_rw [he,←mul_sum] at hEnergy
  obtain ⟨w,hw⟩ : ∃ w, ψ w ≠ 0 := by
    by_contra! h
    exact hψ (funext h)
  have hs : 0 < ∑ v, normSq (ψ v) :=
    Finset.sum_pos' (fun _ _ => normSq_nonneg _) ⟨w,mem_univ _,normSq_pos.mpr hw⟩
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (hEnergy ▸ hpos) hs)

#print axioms pauli_dot_exchange
#print axioms casimir_exchange_deficit
#print axioms casimir_deficit_energy
#print axioms maximum_sector_iff
#print axioms eigenvalue_re_le_maximum

end AKLT.SpinCasimir
