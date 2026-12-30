import NT.NetworkScience.DeletionOrdering.MovingReferenceRounding
import NT.NetworkScience.DeletionOrdering.WeightedTableConcentration

open Filter Finset
open scoped Topology Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

open Match

lemma bounded_floor_fraction (N : ℕ→ℕ) (hN : Tendsto (fun n => (N n:ℝ)) atTop atTop)
    {e : ℝ} (he : 0≤e) (r : ℕ→ℕ) (hr : ∀ n,r n≤1) :
    Tendsto (fun n => ((⌊(N n:ℝ)*e⌋₊ + r n : ℕ):ℝ)/(N n:ℝ)) atTop (𝓝 e) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hInv : Tendsto (fun n => (N n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hInv
  filter_upwards [hN.eventually (eventually_gt_atTop (0:ℝ))] with n hn
  have hl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (N n)) he)
  have hu := Nat.lt_floor_add_one ((N n:ℝ)*e)
  have hr' : (r n:ℝ)≤1 := by exact_mod_cast hr n
  rw [Real.norm_eq_abs,div_sub' hn.ne',abs_div,abs_of_nonneg hn.le,← one_div,
    div_le_div_iff_of_pos_right hn,Nat.cast_add,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (r n)]

lemma comparison_of_fraction_limits (N x y z : ℕ→ℕ)
    (hN : Tendsto (fun n => (N n:ℝ)) atTop atTop) {a b c : ℝ}
    (hx : Tendsto (fun n => (x n:ℝ)/(N n:ℝ)) atTop (𝓝 a))
    (hy : Tendsto (fun n => (y n:ℝ)/(N n:ℝ)) atTop (𝓝 b))
    (hz : Tendsto (fun n => (z n:ℝ)/(N n:ℝ)) atTop (𝓝 c))
    (h : b+c<a) (k : ℕ) :
    ∀ᶠ n in atTop, y n+z n+k≤x n := by
  have hsmall : Tendsto (fun n => (k:ℝ)/(N n:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp hN).const_mul (k:ℝ)
  have hnear := ((hy.add hz).add hsmall)
  rw [add_zero] at hnear
  filter_upwards [hnear.eventually_lt hx h,hN.eventually (eventually_gt_atTop (0:ℝ))] with n hh hn
  rw [← add_div,← add_div,div_lt_div_iff_of_pos_right hn] at hh
  exact (show y n+z n+k<x n by exact_mod_cast hh).le

/-- A varying even stub population whose margins approach those of the
positive target table has feasible reference tables converging to it.
Only zero or one unit is added to either corrected off-diagonal cell. -/
theorem moving_reference_tables
    {A : ℕ→Type*} [∀ n,Fintype (A n)] (color : ∀ n,A n→Type3) (E : Table)
    (hE : ∀ i j,0<E i j) (hsE : ∀ i j,E i j=E j i)
    (hN : Tendsto (fun n => (Fintype.card (A n):ℝ)) atTop atTop)
    (hm : ∀ i, Tendsto (fun n => (Fintype.card (Row (color n) i):ℝ)/(Fintype.card (A n):ℝ))
      atTop (𝓝 (∑ j,E i j)))
    (heven : ∀ᶠ n in atTop,Fintype.card (A n)%2=0) :
    ∃ M₀ : ℕ→Type3→Type3→ℕ, (∀ᶠ n in atTop,Nonempty (Full (color n) (M₀ n))) ∧
      Tendsto (fun n => normalizedIncidence (M₀ n) (Fintype.card (A n))) atTop (𝓝 fun z => E z.1 z.2) := by
  let N (n : ℕ) := Fintype.card (A n)
  let m (i : Type3) (n : ℕ) := Fintype.card (Row (color n) i)
  let b (i j : Type3) (n : ℕ) := ⌊(N n:ℝ)*E i j⌋₊
  let r02 n := (m 0 n-b 0 1 n-b 0 2 n)%2
  let r12 n := (m 1 n-b 0 1 n-b 1 2 n)%2
  let M₀ n := roundTable (fun i => m i n) (b 0 1 n) (b 0 2 n) (b 1 2 n)
  have hb (i j : Type3) :
      Tendsto (fun n => (b i j n:ℝ)/(N n:ℝ)) atTop (𝓝 (E i j)) := by
    simpa only [b,add_zero] using bounded_floor_fraction N hN (hE i j).le (fun _ => 0) (fun _ => (show (0:ℕ)≤1 by decide))
  have hb02 : Tendsto (fun n => ((b 0 2 n+r02 n:ℕ):ℝ)/(N n:ℝ)) atTop (𝓝 (E 0 2)) :=
    bounded_floor_fraction N hN (hE 0 2).le r02 (fun n => by dsimp [r02]; omega)
  have hb12 : Tendsto (fun n => ((b 1 2 n+r12 n:ℕ):ℝ)/(N n:ℝ)) atTop (𝓝 (E 1 2)) :=
    bounded_floor_fraction N hN (hE 1 2).le r12 (fun n => by dsimp [r12]; omega)
  have hc₀ := comparison_of_fraction_limits N (m 0) (b 0 1) (b 0 2) hN
    (hm 0) (hb 0 1) (hb 0 2) (by rw [Fin.sum_univ_three]; linarith [hE 0 0]) 0
  have hc₁ := comparison_of_fraction_limits N (m 1) (b 0 1) (b 1 2) hN
    (hm 1) (by simpa only [hsE 0 1] using hb 0 1) (hb 1 2)
    (by rw [Fin.sum_univ_three]; linarith [hE 1 1]) 0
  have hc₂ := comparison_of_fraction_limits N (m 2) (b 0 2) (b 1 2) hN
    (hm 2) (by simpa only [hsE 0 2] using hb 0 2) (by simpa only [hsE 1 2] using hb 1 2)
    (by rw [Fin.sum_univ_three]; linarith [hE 2 2]) 2
  simp only [add_zero] at hc₀ hc₁
  refine ⟨M₀,?_,?_⟩
  · filter_upwards [hc₀,hc₁,hc₂,heven] with n h0 h1 h2 he
    exact ⟨realizeRoundTable (color n) _ _ _ h0 h1 h2 he⟩
  have hnorm (i j : Type3) :
      Tendsto (fun n => (M₀ n i j:ℝ)/(N n:ℝ)) atTop (𝓝 (E i j)) := by
    have hh01 : Tendsto (fun n => (M₀ n 0 1:ℝ)/(N n:ℝ)) atTop (𝓝 (E 0 1)) := hb 0 1
    have hh02 : Tendsto (fun n => (M₀ n 0 2:ℝ)/(N n:ℝ)) atTop (𝓝 (E 0 2)) := hb02
    have hh12 : Tendsto (fun n => (M₀ n 1 2:ℝ)/(N n:ℝ)) atTop (𝓝 (E 1 2)) := hb12
    have hl (a b : Type3)
        (h : Tendsto (fun n => (M₀ n a b:ℝ)/(N n:ℝ)) atTop (𝓝 (E a b))) :
        Tendsto (fun n => (M₀ n b a:ℝ)/(N n:ℝ)) atTop (𝓝 (E b a)) := by
      rw [← hsE a b]
      exact h.congr (fun n => by dsimp [M₀]; rw [roundTable_symm _ _ _ _ a b])
    have hrMax (i : Type3) : ∀ᶠ n in atTop, ∑ j,M₀ n i j=m i n := by
      filter_upwards [hc₀,hc₁,hc₂] with n h0 h1 h2
      exact roundTable_rows _ _ _ _ h0 h1 h2 i
    have hd (a b c : Type3) (hEa : (∑ j,E a j)-E a b-E a c=E a a)
        (hR : ∀ n, (∑ j,M₀ n a j)=M₀ n a a+M₀ n a b+M₀ n a c)
        (hb' : Tendsto (fun n => (M₀ n a b:ℝ)/(N n:ℝ)) atTop (𝓝 (E a b)))
        (hc' : Tendsto (fun n => (M₀ n a c:ℝ)/(N n:ℝ)) atTop (𝓝 (E a c))) :
        Tendsto (fun n => (M₀ n a a:ℝ)/(N n:ℝ)) atTop (𝓝 (E a a)) := by
      have h := ((hm a).sub hb').sub hc'
      rw [hEa] at h
      apply h.congr'
      filter_upwards [hrMax a] with n hn
      have he : (m a n:ℝ)=(M₀ n a a:ℝ)+(M₀ n a b:ℝ)+(M₀ n a c:ℝ) := by exact_mod_cast (hn.symm.trans (hR n))
      change (m a n:ℝ)/(N n:ℝ)-_ -_ =_
      rw [he,add_div,add_div]
      ring
    have hd0 := hd 0 1 2 (by rw [Fin.sum_univ_three]; ring)
      (fun n => by rw [Fin.sum_univ_three]) hh01 hh02
    have hd1 := hd 1 0 2 (by rw [Fin.sum_univ_three]; ring)
      (fun n => by rw [Fin.sum_univ_three]; omega) (hl 0 1 hh01) hh12
    have hd2 := hd 2 0 1 (by rw [Fin.sum_univ_three]; ring)
      (fun n => by rw [Fin.sum_univ_three]; omega) (hl 0 2 hh02) (hl 1 2 hh12)
    fin_cases i <;> fin_cases j <;> first
      | exact hd0 | exact hd1 | exact hd2 | exact hh01 | exact hh02 | exact hh12
      | exact hl 0 1 hh01 | exact hl 0 2 hh02 | exact hl 1 2 hh12
  exact tendsto_pi_nhds.mpr (fun z => hnorm z.1 z.2)

/-- Eq. (29) table concentration along arbitrary even populations
with convergent row fractions. This result places no restriction on
the rates at which the initial degree class counts approach the limit. -/
theorem weighted_tables_concentrate_moving_rows
    {A : ℕ→Type*} [∀ n,Fintype (A n)] (color : ∀ n,A n→Type3) (E : Table)
    (hE : jointLaw E) (hN : Tendsto (fun n => (Fintype.card (A n):ℝ)) atTop atTop)
    (hm : ∀ i, Tendsto (fun n => (Fintype.card (Row (color n) i):ℝ)/(Fintype.card (A n):ℝ))
      atTop (𝓝 (marginal i)))
    (heven : ∀ᶠ n in atTop,Fintype.card (A n)%2=0) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n => weightedTableProbability (color n) E
      (fun M => ε ≤ ‖normalizedIncidence M (Fintype.card (A n))-(fun z => E z.1 z.2)‖))
      atTop (𝓝 0) := by
  obtain ⟨M₀,hm₀,ht₀⟩ := moving_reference_tables color E hE.2.1 hE.1 hN
    (fun i => by rw [hE.2.2 i]; exact hm i) heven
  have hMass : (∑ z : Type3×Type3,E z.1 z.2)=1 := by
    rw [Fintype.sum_prod_type']
    simp_rw [hE.2.2]
    exact marginal_sum
  exact weighted_tables_concentrate_nearby color E hE.2.1 hMass M₀ hm₀ ht₀ hN hε

#print axioms moving_reference_tables
#print axioms weighted_tables_concentrate_moving_rows

end Pairing
end
end Newman
