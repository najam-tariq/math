import NT.StatisticsAndLearning.Interpolation.Training
import NT.StatisticsAndLearning.Interpolation.Occupancy
import Mathlib.Data.Fin.Tuple.Basic

namespace EMC

open Finset
open scoped BigOperators

noncomputable section

def majorityTraining (k m : ℕ) : ℝ := expectedEmpirical (k:=k) (m:=m) (fun _=>1)

def binMass (m j : ℕ) (p : ℝ) : ℝ :=
  (m.choose j:ℝ)*p^j*(1-p)^(m-j)

def totalSign {n : ℕ} (a : CoinDraw n) : ℝ := ∑ i, sgn (good (a i))

def meanAbsSign (n : ℕ) : ℝ := avg (fun a : CoinDraw n=>|totalSign a|)

def minority (n : ℕ) : ℝ :=
  if n=0 then 0 else (1-meanAbsSign n/(n:ℝ))/2

theorem sign_abs (b : Bool) : |sgn b|=1 := by cases b <;> norm_num [sgn]

theorem totalSign_abs_le {n : ℕ} (a : CoinDraw n) : |totalSign a|≤n := by
  unfold totalSign
  exact (abs_sum_le_sum_abs _ _).trans_eq (by simp [sign_abs])

theorem meanAbsSign_nonneg (n : ℕ) : 0≤meanAbsSign n := by
  simpa [meanAbsSign] using avg_mono (fun a : CoinDraw n=>abs_nonneg (totalSign a))

theorem meanAbsSign_bound (n : ℕ) : meanAbsSign n≤n := by
  refine (avg_mono totalSign_abs_le).trans_eq ?_
  rw [avg_const]

theorem minority_nonneg (n : ℕ) : 0≤minority n := by
  unfold minority
  split
  · exact le_rfl
  · next h =>
    have hn : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero h
    have hq : meanAbsSign n/(n:ℝ)≤1 := (div_le_iff₀ hn).mpr (by simpa using meanAbsSign_bound n)
    linarith

theorem minority_le_half (n : ℕ) : minority n≤1/2 := by
  unfold minority
  split
  · norm_num
  · have h : 0≤meanAbsSign n/(n:ℝ) := div_nonneg (meanAbsSign_nonneg n) (by positivity)
    linarith

theorem minority_one : minority 1=0 := by
  have he : meanAbsSign 1=1 := by
    unfold meanAbsSign totalSign
    simp only [Fin.sum_univ_one,sign_abs,avg_const]
  norm_num [minority,he]

theorem avg_removed {n : ℕ} (i : Fin (n+1)) (f : CoinDraw n→ℝ) :
    avg (fun a : CoinDraw (n+1)=>f (i.removeNth a))=avg f := by
  let e := Fin.insertNthEquiv (fun _ : Fin (n+1)=>Coins) i
  rw [←avg_equiv e (fun a : CoinDraw (n+1)=>f (i.removeNth a)),avg_product]
  have h (b : Coins) (q : CoinDraw n) : i.removeNth (e (b,q))=q :=
    congrArg Prod.snd (e.left_inv (b,q))
  simp_rw [h,avg_const]

theorem sum_removeNth {n : ℕ} (i : Fin (n+1)) (a : CoinDraw (n+1)) :
    totalSign (i.removeNth a)=totalSign a-sgn (good (a i)) := by
  unfold totalSign
  have he := Fin.sum_univ_succAbove (fun j=>sgn (good (a j))) i
  change (∑ j, sgn (good (a (i.succAbove j)))) =
    (∑ j, sgn (good (a j)))-sgn (good (a i))
  linarith only [he]

theorem meanAbsSign_leaveOneOut (n : ℕ) :
    (n:ℝ)*meanAbsSign (n+1) ≤ (n+1:ℝ)*meanAbsSign n := by
  have h (a : CoinDraw (n+1)) :
      (n:ℝ)*|totalSign a| ≤ ∑ i : Fin (n+1), |totalSign (i.removeNth a)| := by
    have he : (∑ i : Fin (n+1), totalSign (i.removeNth a))=(n:ℝ)*totalSign a := by
      simp_rw [sum_removeNth,sum_sub_distrib]
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
      unfold totalSign
      ring
    have hh := abs_sum_le_sum_abs (s:=(univ : Finset (Fin (n+1)))) (fun i=>totalSign (i.removeNth a))
    rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ))] at hh
    exact hh
  have hh := avg_mono h
  rw [avg_mul,avg_sum] at hh
  have he (i : Fin (n+1)) :
      avg (fun a : CoinDraw (n+1)=>|totalSign (i.removeNth a)|)=meanAbsSign n :=
    avg_removed i (fun a : CoinDraw n=>|totalSign a|)
  simp_rw [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at hh
  exact hh

theorem minority_mono : Monotone minority := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases h : n=0
  · subst n
    rw [minority_one]; simp [minority]
  · have h0 : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero h
    have h1 : (0:ℝ)<(n+1:ℕ) := by positivity
    have hh : meanAbsSign (n+1)/((n+1:ℕ):ℝ)≤meanAbsSign n/(n:ℝ) :=
      (div_le_div_iff₀ h1 h0).mpr (by
      push_cast
      simpa only [mul_comm] using meanAbsSign_leaveOneOut n)
    simp only [minority,if_neg h,if_neg (by omega : n+1≠0)]
    linarith

theorem majority_two_formula (a : CoinDraw 2) :
    |totalSign a|=2*(1-ind (good (a 0)≠good (a 1))) := by
  unfold totalSign
  rw [Fin.sum_univ_two]
  rcases Bool.eq_false_or_eq_true (good (a 0)) with h|h <;>
    rcases Bool.eq_false_or_eq_true (good (a 1)) with h'|h' <;> norm_num [sgn,ind,h,h']

theorem distinct_good_probability :
    avg (fun a : CoinDraw 2=>ind (good (a 0)≠good (a 1)))=3/8 := by
  simp_rw [ind_bool_diff,avg_add,
    avg_two (by decide : (0:Fin 2)≠1) (fun c : Coins=>ind (good c=true))
      (fun c : Coins=>ind (good c=false)),
    avg_two (by decide : (0:Fin 2)≠1) (fun c : Coins=>ind (good c=false))
      (fun c : Coins=>ind (good c=true))]
  norm_num [good_avg]

theorem minority_two : minority 2=3/16 := by
  have he : meanAbsSign 2=2*(1-3/8) := by
    unfold meanAbsSign
    simp_rw [majority_two_formula,avg_mul,avg_sub,avg_const,distinct_good_probability]
  norm_num [minority,he]

#print axioms minority_mono
#print axioms minority_two
end
end EMC
