import Mathlib

namespace GaoHan

open Finset
open scoped BigOperators

abbrev Slot := Fin 3
abbrev Word := ℕ → Slot

def nonbacktracking (w : Word) : Prop := ∀ n, w (n+1) ≠ w n

def otherSlots (i : Slot) : Finset Slot := univ.erase i

def numStep (i : Slot) (a : Slot → Slot → ℤ) (r j : Slot) : ℤ :=
  if r=i then -3*a r j + 2*(∑ s∈otherSlots i,a s j) else 3*a r j

def num (w : Word) : ℕ → Slot → Slot → ℤ
  | 0 => fun i j=>if i=j then 1 else 0
  | n+1 => numStep (w n) (num w n)

def coeff (w : Word) (n : ℕ) (i j : Slot) : ℚ :=
  (num w n i j : ℚ)/3^n

def introduced (w : Word) (n : ℕ) : Slot → ℚ := coeff w (n+1) (w n)

theorem num_retained_dvd (w : Word) (n : ℕ) {i : Slot} (hi : i≠w n) (j : Slot) :
    (3:ℤ) ∣ num w (n+1) i j := by
  simp [num,numStep,hi]

theorem first_num_primitive (w : Word) :
    ∃ j : Slot, ¬ (3:ℤ) ∣ num w 1 (w 0) j := by
  obtain ⟨j,hj⟩ := exists_ne (w 0)
  refine ⟨j,?_⟩
  have hv : (∑ s∈otherSlots (w 0), (if s=j then (1:ℤ) else 0))=1 := by
    simp [otherSlots,hj]
  simp [num,numStep,hj.symm,hv]

theorem new_num_primitive {w : Word} (hw : nonbacktracking w) :
    ∀ n : ℕ, ∃ j : Slot, ¬ (3:ℤ) ∣ num w (n+1) (w n) j := by
  intro n
  induction n with
  | zero => exact first_num_primitive w
  | succ n ih =>
    obtain ⟨j,hj⟩ := ih
    have hprev : w n ≠ w (n+1) := (hw n).symm
    have hprev_mem : w n ∈ otherSlots (w (n+1)) := by simp [otherSlots,hprev]
    let s := (otherSlots (w (n+1))).erase (w n)
    have he : (∑ r∈otherSlots (w (n+1)),num w (n+1) r j) =
        num w (n+1) (w n) j + ∑ r∈s,num w (n+1) r j := by
      exact (add_sum_erase _ _ hprev_mem).symm
    have hh : (3:ℤ) ∣ ∑ r∈s,num w (n+1) r j := by
      apply Finset.dvd_sum
      intro r hr
      exact num_retained_dvd w n (mem_erase.mp hr).1 j
    refine ⟨j,?_⟩
    intro h
    simp only [num,numStep] at h
    change (3:ℤ) ∣
      -3*num w (n+1) (w (n+1)) j + 2*(∑ r∈otherSlots (w (n+1)),num w (n+1) r j) at h
    rw [he] at h
    exact hj (by omega)

private theorem no_old_fraction {m n : ℕ} {a b : ℤ} (h : m<n)
    (hb : ¬ (3:ℤ) ∣ b) : (b:ℚ)/3^n ≠ (a:ℚ)/3^m := by
  intro he
  have ht : n=m+(n-m) := by omega
  have hq := (div_eq_div_iff (by positivity : (3:ℚ)^n≠0)
    (by positivity : (3:ℚ)^m≠0)).mp he
  have hpower : (3:ℚ)^n=3^m*3^(n-m) := by
    rw [←pow_add,←ht]
  rw [hpower] at hq
  have hp : (b:ℚ)=(a:ℚ)*3^(n-m) := by
    apply mul_left_cancel₀ (by positivity : (3:ℚ)^m ≠ 0)
    calc
      (3:ℚ)^m*(b:ℚ)=(b:ℚ)*3^m := mul_comm ..
      _=(a:ℚ)*(3^m*3^(n-m)) := hq
      _=3^m*((a:ℚ)*3^(n-m)) := by ring
  have hZ : b=a*(3:ℤ)^(n-m) := by exact_mod_cast hp
  have hsucc : n-m=(n-m-1)+1 := by omega
  apply hb
  rw [hZ,hsucc,pow_succ]
  exact ⟨a*3^(n-m-1), by ring⟩

/-- Every introduced vertex has a coordinate whose reduced denominator
is exactly the next power of three. It cannot lie on any earlier grid. -/
theorem introduced_off_old_grid {w : Word} (hw : nonbacktracking w)
    (n m : ℕ) (hm : m≤n) :
    ∃ j : Slot, ∀ a : ℤ, introduced w n j ≠ (a:ℚ)/3^m := by
  obtain ⟨j,hj⟩ := new_num_primitive hw n
  exact ⟨j, fun a=>no_old_fraction (by omega) hj⟩

theorem introduced_ne_earlier_coeff {w : Word} (hw : nonbacktracking w)
    (n m : ℕ) (hm : m≤n) (i : Slot) :
    introduced w n ≠ coeff w m i := by
  obtain ⟨j,hj⟩ := introduced_off_old_grid hw n m hm
  intro h
  exact hj (num w m i j) (congrFun h j)

theorem introduced_injective {w : Word} (hw : nonbacktracking w) :
    Function.Injective (introduced w) := by
  intro n m he
  rcases lt_trichotomy n m with h|rfl|h
  · exact (introduced_ne_earlier_coeff hw m (n+1) (by omega) (w n) he.symm).elim
  · rfl
  · exact (introduced_ne_earlier_coeff hw n (m+1) (by omega) (w m) he).elim

theorem coeff_zero (w : Word) (i j : Slot) :
    coeff w 0 i j=(if i=j then 1 else 0) := by
  by_cases h:i=j <;> simp [coeff,num,h]

theorem coeff_retained (w : Word) (n : ℕ) {i : Slot} (hi : i≠w n) :
    coeff w (n+1) i=coeff w n i := by
  funext j
  simp only [coeff,num,numStep,if_neg hi,Int.cast_mul,Int.cast_ofNat,pow_succ]
  field_simp

theorem coeff_reflection (w : Word) (n : ℕ) (j : Slot) :
    introduced w n j= -(coeff w n (w n) j) +
      (2/3:ℚ)*(∑ r∈otherSlots (w n),coeff w n r j) := by
  simp only [introduced,coeff,num,numStep,ite_true,Int.cast_add,Int.cast_mul,
    Int.cast_neg,Int.cast_ofNat,Int.cast_sum,pow_succ,← Finset.sum_div]
  field_simp

#print axioms introduced_off_old_grid
#print axioms introduced_injective
#print axioms coeff_reflection

end GaoHan
