import NT.DynamicalSystems.AutonomousAttractor.RoofEigenReduction
import Mathlib.Data.Int.LeastGreatest

namespace AutonomousStrange

open Equiv MeasureTheory Set Filter Function
open scoped Topology ENNReal
noncomputable section

/-- An invertible measurable base and a roof bounded uniformly away
from zero. There is no periodicity assumption on the roof. -/
structure RoofClock (X : Type*) [MeasurableSpace X] where
  base : Perm X
  base_measurable : Measurable base
  base_inv_measurable : Measurable base.symm
  roof : X→ℝ
  roof_measurable : Measurable roof
  lower : ℝ
  lower_pos : 0 < lower
  lower_le : ∀ x, lower ≤ roof x

namespace RoofClock

variable {X : Type*} [MeasurableSpace X]

def iterate (C : RoofClock X) (n : ℤ) (x : X) : X := (C.base^n) x

@[simp] theorem iterate_zero (C : RoofClock X) (x : X) : C.iterate 0 x = x := by
  simp [iterate]

theorem iterate_add (C : RoofClock X) (n m : ℤ) (x : X) :
    C.iterate (n+m) x = C.iterate m (C.iterate n x) := by
  rw [iterate,add_comm,zpow_add,Perm.mul_apply]
  rfl

theorem iterate_measurable (C : RoofClock X) (n : ℤ) : Measurable (C.iterate n) := by
  induction n using Int.induction_on with
  | zero => simpa only [iterate_zero] using (measurable_id : Measurable (id : X→X))
  | succ k ih =>
    have h : (C.iterate ((k:ℤ)+1)) = (C.base : X→X) ∘ C.iterate (k:ℤ) := by
      funext x
      rw [iterate_add]
      simp [iterate]
    rw [h]
    exact C.base_measurable.comp ih
  | pred k ih =>
    have h : (C.iterate (-(k:ℤ)-1)) = (C.base.symm : X→X) ∘ C.iterate (-(k:ℤ)) := by
      funext x
      rw [sub_eq_add_neg,iterate_add]
      simp [iterate,Perm.inv_def]
    rw [h]
    exact C.base_inv_measurable.comp ih

private def rise (C : RoofClock X) (x : X) : ℕ→ℝ
  | 0 => 0
  | n+1 => rise C x n + C.roof (C.iterate n x)

private def fall (C : RoofClock X) (x : X) : ℕ→ℝ
  | 0 => 0
  | n+1 => fall C x n - C.roof (C.iterate (-(n:ℤ)-1) x)

/-- Signed heights of the section visits relative to the starting base. -/
def height (C : RoofClock X) (x : X) : ℤ→ℝ
  | .ofNat n => rise C x n
  | .negSucc n => fall C x (n+1)

@[simp] theorem height_zero (C : RoofClock X) (x : X) : C.height x 0=0 := rfl

theorem height_succ (C : RoofClock X) (x : X) (n : ℤ) :
    C.height x (n+1) = C.height x n+C.roof (C.iterate n x) := by
  cases n with
  | ofNat k => rfl
  | negSucc k =>
    cases k with
    | zero =>
      change 0=0-C.roof (C.iterate (-1) x)+C.roof (C.iterate (-1) x)
      ring
    | succ k =>
      change fall C x (k+1)=fall C x (k+2)+C.roof (C.iterate (-((k+1:ℕ):ℤ)-1) x)
      have h : fall C x (k+2) =
          fall C x (k+1)-C.roof (C.iterate (-((k+1:ℕ):ℤ)-1) x) := rfl
      rw [h]
      ring

/-- The signed return heights satisfy the exact group cocycle identity. -/
theorem height_add (C : RoofClock X) (x : X) (n m : ℤ) :
    C.height x (n+m)=C.height x n+C.height (C.iterate n x) m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, height_succ, ih, height_succ, iterate_add, add_assoc]
  | pred k ih =>
    have hl := C.height_succ x (n+(-(k:ℤ)-1))
    have hr := C.height_succ (C.iterate n x) (-(k:ℤ)-1)
    rw [show n+(-(k:ℤ)-1)+1=n+ -(k:ℤ) by omega,iterate_add] at hl
    rw [sub_add_cancel] at hr
    linarith only [hl,hr,ih]

theorem height_measurable (C : RoofClock X) (n : ℤ) : Measurable (fun x => C.height x n) := by
  induction n using Int.induction_on with
  | zero => simpa only [height_zero] using (measurable_const : Measurable (fun _ : X => (0:ℝ)))
  | succ k ih =>
    simpa only [height_succ] using ih.add (C.roof_measurable.comp (C.iterate_measurable (k:ℤ)))
  | pred k ih =>
    have he : (fun x => C.height x (-(k:ℤ)-1)) =
        fun x => C.height x (-(k:ℤ))-C.roof (C.iterate (-(k:ℤ)-1) x) := by
      funext x
      have ht := C.height_succ x (-(k:ℤ)-1)
      rw [sub_add_cancel] at ht
      linarith only [ht]
    rw [he]
    exact ih.sub (C.roof_measurable.comp (C.iterate_measurable (-(k:ℤ)-1)))

theorem height_strictMono (C : RoofClock X) (x : X) : StrictMono (C.height x) := by
  apply strictMono_int_of_lt_succ
  intro n
  rw [height_succ]
  exact lt_add_of_pos_right _ (C.lower_pos.trans_le (C.lower_le _))

theorem height_minus_linear_mono (C : RoofClock X) (x : X) :
    Monotone (fun n : ℤ => C.height x n-(n:ℝ)*C.lower) := by
  apply monotone_int_of_le_succ
  intro n
  simp only [height_succ,Int.cast_add,Int.cast_one]
  have h := C.lower_le (C.iterate n x)
  linarith only [h]

theorem height_le_linear (C : RoofClock X) (x : X) {n : ℤ} (h : n≤0) :
    C.height x n ≤ (n:ℝ)*C.lower := by
  have hl := C.height_minus_linear_mono x h
  simp only [height_zero,Int.cast_zero,zero_mul,sub_zero] at hl
  linarith only [hl]

theorem linear_le_height (C : RoofClock X) (x : X) {n : ℤ} (h : 0 ≤ n) :
    (n:ℝ)*C.lower ≤ C.height x n := by
  have hl := C.height_minus_linear_mono x h
  simp only [height_zero,Int.cast_zero,zero_mul,sub_zero] at hl
  linarith only [hl]

theorem exists_height_interval (C : RoofClock X) (x : X) (s : ℝ) :
    ∃ n : ℤ, C.height x n ≤ s ∧ s < C.height x (n+1) := by
  let l := min 0 ⌊s/C.lower⌋
  let u := max 0 ⌈s/C.lower⌉
  have hl : C.height x l ≤ s := by
    have h₁ := C.height_le_linear x (n := l) (min_le_left 0 _)
    have h₂ : (l:ℝ) ≤ (⌊s/C.lower⌋:ℤ) := by exact_mod_cast (min_le_right (0:ℤ) ⌊s/C.lower⌋)
    have h₃ := h₂.trans (Int.floor_le _)
    exact h₁.trans ((le_div_iff₀ C.lower_pos).mp h₃)
  have hu : s ≤ C.height x u := by
    have h₁ := C.linear_le_height x (n := u) (le_max_left 0 _)
    have h₂ : ((⌈s/C.lower⌉:ℤ):ℝ) ≤ (u:ℝ) := by exact_mod_cast (le_max_right (0:ℤ) ⌈s/C.lower⌉)
    exact ((div_le_iff₀ C.lower_pos).mp ((Int.le_ceil _).trans h₂)).trans h₁
  have hB : ∀ n, C.height x n ≤ s → n ≤ u := fun n hn =>
    le_of_not_gt (fun he => (not_lt_of_ge (hn.trans hu)) (C.height_strictMono x he))
  obtain ⟨n,hn,hm⟩ := Int.exists_greatest_of_bdd ⟨u,hB⟩ ⟨l,hl⟩
  exact ⟨n,hn,lt_of_not_ge fun hh => by have h := hm _ hh; omega⟩

def indexAt (C : RoofClock X) (x : X) (s : ℝ) : ℤ :=
  (C.exists_height_interval x s).choose

theorem indexAt_spec (C : RoofClock X) (x : X) (s : ℝ) :
    C.height x (C.indexAt x s) ≤ s ∧ s < C.height x (C.indexAt x s+1) :=
  (C.exists_height_interval x s).choose_spec

theorem indexAt_eq (C : RoofClock X) (x : X) (s : ℝ) (n : ℤ)
    (h₁ : C.height x n ≤ s) (h₂ : s < C.height x (n+1)) :
    C.indexAt x s=n := by
  obtain ⟨hP,hQ⟩ := C.indexAt_spec x s
  apply le_antisymm
  · by_contra! hc
    exact (not_lt_of_ge ((C.height_strictMono x).monotone (by omega : n+1 ≤ C.indexAt x s) |>.trans hP)) h₂
  · by_contra! hc
    exact (not_lt_of_ge ((C.height_strictMono x).monotone (by omega : C.indexAt x s+1 ≤ n) |>.trans h₁)) hQ

end RoofClock

#print axioms RoofClock.height_add
#print axioms RoofClock.indexAt_eq

end
end AutonomousStrange
