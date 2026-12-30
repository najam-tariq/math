import Mathlib

namespace BasinCrisis

noncomputable section

/-- The normal-to-normal block in the order fast, slow. -/
structure NormalBlock (E : Type*) where
  lam : E
  b : E
  c : E
  a : E

structure NearNormalBlock (N : NormalBlock ℂ) (L : ℝ) : Prop where
  lam : ‖N.lam - (L : ℂ)‖ ≤ 1/8
  b : ‖N.b‖ ≤ 1/8
  c : ‖N.c‖ ≤ 1/8
  a : ‖N.a - 1‖ ≤ 1/8

def slowNumerator (N : NormalBlock ℂ) (u : ℂ) : ℂ := N.a * u - N.b

def fastQuotient (N : NormalBlock ℂ) (u : ℂ) : ℂ := N.lam - N.c * u

def slowProjective (N : NormalBlock ℂ) (u : ℂ) : ℂ := slowNumerator N u / fastQuotient N u

theorem norm_quotient_variation {x y d e : ℂ} {D : ℝ} (hD : 0 < D)
    (hd : D ≤ ‖d‖) (he : D ≤ ‖e‖) :
    ‖x / d - y / e‖ ≤ ‖x - y‖ / D + ‖y‖ * ‖e - d‖ / D ^ 2 := by
  have hn := norm_pos_iff.mp (hD.trans_le hd)
  have hm := norm_pos_iff.mp (hD.trans_le he)
  have hid : x / d - y / e = (x - y) / d + (y * (e - d)) / (d * e) := by
    field_simp [hn, hm]
    ring
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_div, norm_mul, norm_mul]
  have h₂ : D ^ 2 ≤ ‖d‖ * ‖e‖ := by
    rw [pow_two]
    exact mul_le_mul hd he hD.le (norm_nonneg _)
  exact add_le_add (div_le_div_of_nonneg_left (norm_nonneg _) hD hd)
    (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_pos_of_pos hD) h₂)

theorem nearNormal_a_bound {N : NormalBlock ℂ} {L : ℝ} (hN : NearNormalBlock N L) :
    ‖N.a‖ ≤ 9/8 := by
  have h := norm_sub_norm_le N.a (1 : ℂ)
  rw [norm_one] at h
  linarith [hN.a]

theorem slow_numerator_bound {N : NormalBlock ℂ} {L : ℝ}
    (hN : NearNormalBlock N L) {u : ℂ} (hu : ‖u‖ ≤ 1/4) :
    ‖slowNumerator N u‖ ≤ 13/32 := by
  calc
    _ ≤ ‖N.a‖ * ‖u‖ + ‖N.b‖ := by rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ (9/8) * (1/4) + 1/8 :=
      add_le_add (mul_le_mul (nearNormal_a_bound hN) hu (norm_nonneg _) (by norm_num)) hN.b
    _ = _ := by norm_num

theorem fast_quotient_bound {N : NormalBlock ℂ} {L : ℝ}
    (hL : 3 ≤ L) (hN : NearNormalBlock N L) {u : ℂ} (hu : ‖u‖ ≤ 1/4) :
    (5/2 : ℝ) ≤ ‖fastQuotient N u‖ := by
  have hLam := norm_sub_norm_le (L : ℂ) N.lam
  rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ L)] at hLam
  have hmul := mul_le_mul hN.c hu (norm_nonneg u) (by norm_num)
  have hq := norm_sub_norm_le N.lam (N.c * u)
  rw [norm_mul] at hq
  unfold fastQuotient
  linarith [hN.lam]

theorem fast_quotient_ne_zero {N : NormalBlock ℂ} {L : ℝ}
    (hL : 3 ≤ L) (hN : NearNormalBlock N L) {u : ℂ} (hu : ‖u‖ ≤ 1/4) :
    fastQuotient N u ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 5/2).trans_le (fast_quotient_bound hL hN hu))

/-- The whole rational update maps the quarter ball strictly inside
itself; both off-diagonal entries are retained. -/
theorem slow_projective_ball {N : NormalBlock ℂ} {L : ℝ}
    (hL : 3 ≤ L) (hN : NearNormalBlock N L) {u : ℂ} (hu : ‖u‖ ≤ 1/4) :
    ‖slowProjective N u‖ ≤ 13/80 := by
  rw [slowProjective, norm_div]
  have h := div_le_div_of_nonneg_left (norm_nonneg (slowNumerator N u))
    (by norm_num : (0 : ℝ) < 5/2) (fast_quotient_bound hL hN hu)
  apply h.trans
  exact (div_le_div_of_nonneg_right (slow_numerator_bound hN hu) (by norm_num : (0:ℝ) ≤ 5/2)).trans_eq (by norm_num)

/-- Supremum contraction in the graph slope, for the actual quotient. -/
theorem slow_projective_contract {N : NormalBlock ℂ} {L : ℝ}
    (hL : 3 ≤ L) (hN : NearNormalBlock N L) {u v : ℂ} (hu : ‖u‖ ≤ 1/4) (hv : ‖v‖ ≤ 1/4) :
    ‖slowProjective N u - slowProjective N v‖ ≤ (1/2) * ‖u - v‖ := by
  have hnum : ‖slowNumerator N u - slowNumerator N v‖ ≤ (9/8) * ‖u - v‖ := by
    rw [show slowNumerator N u - slowNumerator N v = N.a * (u - v) by unfold slowNumerator; ring,
      norm_mul]
    exact mul_le_mul_of_nonneg_right (nearNormal_a_bound hN) (norm_nonneg _)
  have hden : ‖fastQuotient N v - fastQuotient N u‖ ≤ (1/8) * ‖u - v‖ := by
    rw [show fastQuotient N v - fastQuotient N u = N.c * (u - v) by unfold fastQuotient; ring,
      norm_mul]
    exact mul_le_mul_of_nonneg_right hN.c (norm_nonneg _)
  calc
    _ ≤ ‖slowNumerator N u - slowNumerator N v‖ / (5/2) +
          ‖slowNumerator N v‖ * ‖fastQuotient N v - fastQuotient N u‖ / (5/2) ^ 2 :=
      norm_quotient_variation (by norm_num) (fast_quotient_bound hL hN hu) (fast_quotient_bound hL hN hv)
    _ ≤ ((9/8) * ‖u - v‖) / (5/2) + (13/32) * ((1/8) * ‖u - v‖) / (5/2) ^ 2 := by
      gcongr
      exact slow_numerator_bound hN hv
    _ = (733/1600) * ‖u - v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)

/-- Uniform coefficient sensitivity at a fixed slope. -/
theorem slow_projective_block_variation {N M : NormalBlock ℂ} {L D : ℝ}
    (hL : 3 ≤ L) (hN : NearNormalBlock N L) (hM : NearNormalBlock M L)
    (hd : 0 ≤ D) (hLam : ‖N.lam - M.lam‖ ≤ D) (hb : ‖N.b - M.b‖ ≤ D)
    (hc : ‖N.c - M.c‖ ≤ D) (ha : ‖N.a - M.a‖ ≤ D)
    {u : ℂ} (hu : ‖u‖ ≤ 1/4) :
    ‖slowProjective N u - slowProjective M u‖ ≤ D := by
  have hnum : ‖slowNumerator N u - slowNumerator M u‖ ≤ (5/4) * D := by
    rw [show slowNumerator N u - slowNumerator M u = (N.a - M.a) * u - (N.b - M.b) by
      unfold slowNumerator; ring]
    calc
      _ ≤ ‖N.a - M.a‖ * ‖u‖ + ‖N.b - M.b‖ := by rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ D * (1/4) + D := add_le_add (mul_le_mul ha hu (norm_nonneg _) hd) hb
      _ = _ := by ring
  have hden : ‖fastQuotient M u - fastQuotient N u‖ ≤ (5/4) * D := by
    rw [norm_sub_rev, show fastQuotient N u - fastQuotient M u =
      (N.lam - M.lam) - (N.c - M.c) * u by unfold fastQuotient; ring]
    calc
      _ ≤ ‖N.lam - M.lam‖ + ‖N.c - M.c‖ * ‖u‖ := by rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ D + D * (1/4) := add_le_add hLam (mul_le_mul hc hu (norm_nonneg _) hd)
      _ = _ := by ring
  calc
    _ ≤ ‖slowNumerator N u - slowNumerator M u‖ / (5/2) +
          ‖slowNumerator M u‖ * ‖fastQuotient M u - fastQuotient N u‖ / (5/2) ^ 2 :=
      norm_quotient_variation (by norm_num) (fast_quotient_bound hL hN hu) (fast_quotient_bound hL hM hu)
    _ ≤ ((5/4) * D) / (5/2) + (13/32) * ((5/4) * D) / (5/2) ^ 2 := by
      gcongr
      exact slow_numerator_bound hM hu
    _ = (93/160) * D := by ring
    _ ≤ _ := by linarith

#print axioms norm_quotient_variation
#print axioms fast_quotient_bound
#print axioms slow_projective_ball
#print axioms slow_projective_contract
#print axioms slow_projective_block_variation

end
end BasinCrisis
