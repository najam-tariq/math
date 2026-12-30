import Witness.LanfordVerifiedCenterColumns

namespace FeigenbaumTangency
open Polynomial
noncomputable section

namespace LanfordPolyBox
open CenterTrace

theorem Encloses.tail_divX {b : LanfordPolyBox} {P : ℚ[X]} (h : b.Encloses P) :
    Encloses b.tail P.divX := by
  intro n
  rw [Polynomial.coeff_divX]
  have hn := h (n+1)
  cases b with
  | nil => exact hn
  | cons a b => simpa only [List.getD_cons_succ,List.tail_cons] using hn

theorem wienerTail_ratWiener (P : ℚ[X]) : wienerTail (lanfordRatWiener P)=lanfordRatWiener P.divX := by
  apply lp.ext
  funext n
  simp only [wienerTail_apply,lanfordRatWiener_apply,Polynomial.coeff_divX]

theorem centerColumn_headTail_semantics (j : ℕ) {B K : ℝ}
    (hh : (((centerColumnBox j).getD 0 0).absUpper:ℝ)≤(lanfordIntervalScale:ℝ)*B)
    (ht : (l1Upper (centerColumnBox j).tail:ℝ)≤(lanfordIntervalScale:ℝ)*K) :
    let N := lanfordWeightedNewtonTangent lanfordWeightedCenter (wienerMonomial j 1)
    |N 0|≤B ∧ ‖wienerTail N‖≤K := by
  obtain ⟨Q,hQ,he⟩ := exists_lanfordCenterColumn_polynomial j
  dsimp only
  rw [he]
  let P := lanfordCenterWeightedColumnPolynomial j Q
  have hp : (centerColumnBox j).Encloses P := centerColumnBox_sound j Q hQ
  have hhead :
      (lanfordIntervalScale:ℝ)* |((P.coeff 0:ℚ):ℝ)|≤(((centerColumnBox j).getD 0 0).absUpper:ℝ) := by
    exact_mod_cast LanfordInterval.absUpper_sound (hp 0)
  have hpos : 0<(lanfordIntervalScale:ℝ) := by exact_mod_cast lanfordIntervalScale_pos
  constructor
  · rw [lanfordRatWiener_apply]
    exact (mul_le_mul_iff_of_pos_left hpos).mp (hhead.trans hh)
  · rw [wienerTail_ratWiener]
    exact (mul_le_mul_iff_of_pos_left hpos).mp ((l1Upper_sound hp.tail_divX).trans ht)

theorem finite_center_column_headTail (j : ℕ) (hj : j<13) :
    let N := lanfordWeightedNewtonTangent lanfordWeightedCenter (wienerMonomial j 1)
    |N 0|≤(if j=0 then (5:ℝ)/1000 else 147/1000) ∧ ‖wienerTail N‖≤(646:ℝ)/1000 := by
  have h :
      ((centerColumnBox j).getD 0 0).absUpper≤(if j=0 then 5000000000000 else 147000000000000) ∧
      l1Upper (centerColumnBox j).tail≤646000000000000 := by
    have hcases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 :=
      by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact column_0_split_checked.2
    · exact column_1_split_checked.2
    · exact column_2_split_checked.2
    · exact column_3_split_checked.2
    · exact column_4_split_checked.2
    · exact column_5_split_checked.2
    · exact column_6_split_checked.2
    · exact column_7_split_checked.2
    · exact column_8_split_checked.2
    · exact column_9_split_checked.2
    · exact column_10_split_checked.2
    · exact column_11_split_checked.2
    · exact column_12_split_checked.2
  apply centerColumn_headTail_semantics j
  · by_cases h0 : j=0
    · rw [if_pos h0] at h ⊢
      have hT : (lanfordIntervalScale:ℝ)*((5:ℝ)/1000)=5000000000000 := by norm_num [lanfordIntervalScale]
      rw [hT]
      exact_mod_cast h.1
    · rw [if_neg h0] at h ⊢
      have hT : (lanfordIntervalScale:ℝ)*((147:ℝ)/1000)=147000000000000 := by norm_num [lanfordIntervalScale]
      rw [hT]
      exact_mod_cast h.1
  · have hT : (lanfordIntervalScale:ℝ)*((646:ℝ)/1000)=646000000000000 := by norm_num [lanfordIntervalScale]
    rw [hT]
    exact_mod_cast h.2

#print axioms finite_center_column_headTail
end LanfordPolyBox
end
end FeigenbaumTangency
