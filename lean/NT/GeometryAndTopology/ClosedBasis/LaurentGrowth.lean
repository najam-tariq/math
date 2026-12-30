import Mathlib

open Finset Filter Topology

namespace FGBasis

noncomputable section

/-- A Laurent trace expression evaluated at the powers of a real base.
Integral exponents, including negative exponents, are allowed. -/
def powEval (p : ℤ →₀ ℂ) (a : ℝ) (m : ℤ) : ℂ :=
  ∑ i ∈ p.support, p i * ((a ^ (i*m) : ℝ):ℂ)

theorem different_values_nonzero_exponent {p : ℤ →₀ ℂ} {a : ℝ}
    (h : powEval p a 0 ≠ powEval p a 1) : ∃ i∈p.support, i≠0 := by
  by_contra! hn
  apply h
  unfold powEval
  apply sum_congr rfl
  intro i hi
  rw [hn i hi]
  simp

theorem growing_direction (p : ℤ →₀ ℂ) {a : ℝ} (ha : 1<a)
    {e k : ℤ} (he : e≠0) (hk : k∈p.support) (hk0 : 0<e*k)
    (hmax : ∀ i∈p.support, e*i≤e*k) (M : ℝ) :
    ∃ m : ℤ, M<‖powEval p a m‖ := by
  let b (i : ℤ) := a^(e*i-e*k)
  let q (n : ℕ) : ℂ := ∑ i∈p.support, p i * ((b i ^ n : ℝ):ℂ)
  have ha0 : 0<a := by linarith
  have hb0 (i : ℤ) : 0<b i := zpow_pos ha0 _
  have hs (i : ℤ) (hi : i∈p.support) (hne : i≠k) : b i<1 := by
    apply zpow_lt_one_of_neg₀ ha
    have hne' : e*i ≠ e*k := fun h => hne (mul_left_cancel₀ he h)
    exact sub_neg.mpr (lt_of_le_of_ne (hmax i hi) hne')
  have hlim : Tendsto q atTop (𝓝 (p k)) := by
    have hterm (i : ℤ) (hi : i∈p.support) :
        Tendsto (fun n : ℕ => p i * ((b i ^ n : ℝ):ℂ)) atTop
          (𝓝 (if i=k then p k else 0)) := by
      by_cases h : i=k
      · subst i
        simp [b]
      · have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (hb0 i).le (hs i hi h)
        have hC : Tendsto (fun n : ℕ => ((b i ^ n : ℝ):ℂ)) atTop (𝓝 0) := by
          simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp h0
        simpa [h] using hC.const_mul (p i)
    have hS := tendsto_finset_sum p.support hterm
    simpa [q,hk] using hS
  let r (n : ℕ) : ℝ := (a^(-(e*k)))^n
  have hr0 (n : ℕ) : 0≤r n := pow_nonneg (zpow_pos ha0 _).le _
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (zpow_pos ha0 _).le
      (zpow_lt_one_of_neg₀ ha (neg_lt_zero.mpr hk0))
  have hq (n : ℕ) :
      q n = powEval p a (e*n) * (r n:ℂ) := by
    unfold q powEval
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro i hi
    have hbase :
        b i ^ n = a ^ (i * (e * (n:ℤ))) * r n := by
      unfold b r
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ ha0.ne']
      congr 1
      ring
    rw [hbase,Complex.ofReal_mul,mul_assoc]
  by_contra! hn
  have hnorm (n : ℕ) : ‖q n‖ ≤ M*r n := by
    rw [hq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hr0 n)]
    exact mul_le_mul_of_nonneg_right (hn _) (hr0 n)
  have hMn : Tendsto (fun n : ℕ => M*r n) atTop (𝓝 0) := by simpa using hr.const_mul M
  have hzero : Tendsto q atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) (Eventually.of_forall hnorm) hMn)
  exact (Finsupp.mem_support_iff.mp hk) (tendsto_nhds_unique hlim hzero)

theorem bilateral_Laurent_unbounded (p : ℤ →₀ ℂ) {a : ℝ} (ha : 1<a)
    (hne : powEval p a 0 ≠ powEval p a 1) (M : ℝ) :
    ∃ m : ℤ, M < ‖powEval p a m‖ := by
  obtain ⟨i,hi,h0⟩ := different_values_nonzero_exponent hne
  let e : ℤ := if 0 < i then 1 else -1
  have he : e≠0 := by unfold e; split <;> decide
  have hi' : 0<e*i := by
    unfold e
    split <;> omega
  let S := p.support.image (e*·)
  have hs : S.Nonempty := ⟨e*i,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩
  obtain ⟨k,hk,hkm⟩ := Finset.mem_image.mp (max'_mem S hs)
  have hm (j : ℤ) (hj : j∈p.support) : e*j≤e*k := by
    rw [hkm]
    exact Finset.le_max' S _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
  exact growing_direction p ha he hk (hi'.trans_le (hm i hi)) hm M

#print axioms bilateral_Laurent_unbounded

end
end FGBasis
