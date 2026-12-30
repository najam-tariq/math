import Mathlib

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology NNReal ENNReal BigOperators
noncomputable section

/-- Center of the Lanford enclosure, in the coordinates of
Hertling–Spandl §2, Table 2 (arXiv:1410.3277). -/
def lanfordCenterU : ℝ := 13.99535280247654509657069657886239

/-- The nine nonconstant coefficients, reindexed from zero.
Every printed decimal is represented exactly. -/
def lanfordCenterTail : ℕ → ℝ
  | 0 => -0.37020336425570944099807863650264
  | 1 => -0.1051644130848705939530670467124
  | 2 => 0.046892245318664173569020642588375
  | 3 => -0.006571964344294895159402341197265625
  | 4 => -0.00092424880356949042888086870078125
  | 5 => 0.0006019977571546570340827287265625
  | 6 => -0.0000726635816090358011441621484375
  | 7 => -0.00003921160572782132082950382843017578125
  | 8 => 0.000001057835068053822221515655517578125
  | _ => 0

theorem lanfordCenterTail_zero {n : ℕ} (hn : 9≤n) : lanfordCenterTail n=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  rfl

theorem lanfordCenterTail_support :
    support (fun n => |lanfordCenterTail n|) ⊆ ↑(Finset.range 9) := by
  intro n hn
  by_contra hh
  have h : 9≤n := Nat.le_of_not_gt (fun ht => hh (Finset.mem_range.mpr ht))
  exact hn (by simp [lanfordCenterTail_zero h])

theorem lanfordCenterTail_norm_summable : Summable (fun n => |lanfordCenterTail n|) :=
  summable_of_hasFiniteSupport ((Finset.range 9).finite_toSet.subset lanfordCenterTail_support)

theorem lanfordCenterTail_mass :
    (∑' n, |lanfordCenterTail n|) < (5305:ℝ)/10000 := by
  rw [tsum_eq_sum (s:=Finset.range 9) (fun n hn => by
    have h : 9≤n := Nat.le_of_not_gt (fun ht => hn (Finset.mem_range.mpr ht))
    simp [lanfordCenterTail_zero h])]
  norm_num [Finset.sum_range_succ,lanfordCenterTail]

/-- A coefficient ball around the printed center in the
actual Lanford norm. The wider radius is adequate for the
real geometry and for a displacement bound of 6e-5 with a
0.9 contraction. Existence in this ball is a separate input. -/
structure LanfordCoefficientEnclosure (u : ℝ) (ν : ℕ → ℝ) : Prop where
  summable_error : Summable (fun n => |ν n-lanfordCenterTail n|)
  norm_error : |u-lanfordCenterU|+(∑' n, |ν n-lanfordCenterTail n|) ≤ (6:ℝ)/10000

/-- Coarse rational bounds sufficient for the full real
branch geometry, using the exact printed enclosure radius. -/
theorem LanfordCoefficientEnclosure.coarse {u : ℝ} {ν : ℕ → ℝ}
    (H : LanfordCoefficientEnclosure u ν) :
    (1399:ℝ)/1000 < u/10 ∧ u/10 < (14:ℝ)/10 ∧
      Summable (fun n => |ν n|) ∧ (∑' n, |ν n|) < (532:ℝ)/1000 := by
  have hNon : 0 ≤ ∑' n, |ν n-lanfordCenterTail n| := tsum_nonneg fun _ => abs_nonneg _
  have hU : |u-lanfordCenterU| ≤ (6:ℝ)/10000 := by linarith only [H.norm_error,hNon]
  have hlr := abs_le.mp hU
  have hl : (1399:ℝ)/1000 < u/10 := by
    norm_num [lanfordCenterU] at hlr
    linarith only [hlr.1]
  have hr : u/10 < (14:ℝ)/10 := by
    norm_num [lanfordCenterU] at hlr
    linarith only [hlr.2]
  have hB (n : ℕ) : |ν n| ≤ |ν n-lanfordCenterTail n|+|lanfordCenterTail n| := by
    simpa only [sub_add_cancel] using abs_add_le (ν n-lanfordCenterTail n) (lanfordCenterTail n)
  have hs := H.summable_error.add lanfordCenterTail_norm_summable
  have hν : Summable (fun n => |ν n|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hB hs
  have ht := hν.tsum_le_tsum hB hs
  rw [H.summable_error.tsum_add lanfordCenterTail_norm_summable] at ht
  exact ⟨hl,hr,hν,by linarith only [ht,H.norm_error,abs_nonneg (u-lanfordCenterU),lanfordCenterTail_mass]⟩

#print axioms lanfordCenterTail_mass
#print axioms LanfordCoefficientEnclosure.coarse

end
end FeigenbaumTangency
