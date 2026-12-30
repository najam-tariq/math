import NT.DynamicalSystems.BasinCrisis.StoppedSecantComparison

namespace BasinCrisis

open Real Set Function Filter Finset
open scoped Topology BigOperators BasinCrisis

noncomputable section

private theorem sum_geom_le_inv {theta : ℝ} (hθ : 0≤theta) (hθ' : theta<1) (n : ℕ) :
    (∑ j ∈ range n, theta^j)≤(1-theta)⁻¹ := by
  rw [geom_sum_eq hθ'.ne,←one_div]
  have hEq : (theta^n-1)/(theta-1)=(1-theta^n)/(1-theta) := by
    field_simp [sub_ne_zero.mpr hθ'.ne,sub_ne_zero.mpr hθ'.ne']
    <;> ring
  rw [hEq]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hθ _)) (sub_nonneg.mpr hθ'.le)

private theorem quotient_from_log_distance {a b K : ℝ} (ha : 0<a) (hb : 0<b)
    (h : |log a-log b|≤K) : a≤exp K*b ∧ b≤exp K*a := by
  have h₁ : log a≤K+log b := by linarith only [(abs_le.mp h).2]
  have h₂ : log b≤K+log a := by linarith only [(abs_le.mp h).1]
  exact ⟨by simpa only [exp_add,exp_log ha,exp_log hb] using exp_le_exp.mpr h₁,
    by simpa only [exp_add,exp_log ha,exp_log hb] using exp_le_exp.mpr h₂⟩

set_option maxHeartbeats 2300000 in
/-- Suppose a cone secant has two endpoints tracking onto a
single horizontal slice. At its first exit from a small
horizontal width, the two terminal widths are comparable.
The secant distortion transfers this into a uniform two-sided
comparison of their initial lengths. No tangent to a
limiting plaque or smooth dependence on the base is needed. -/
theorem tracked_cone_secant_length {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L)
    {S : Set LiftState} (hS : Convex ℝ S) {Λ A B H : ℝ}
    (hJet : HorizontalConeJetBounds L S Λ A B H) (hRoom : 2*(A+B)≤Λ)
    {M W C theta : ℝ} (hM : 1≤M) (hDer : ∀ z∈S, ‖fderiv ℝ L z‖≤M)
    (hW : 0<W) (hC : 0≤C) (hCW : 4*C≤W) (ht : 0≤theta) (ht' : theta<1) :
    ∃ c : ℝ, 1≤c ∧ ∀ (p p' q q' : LiftState),
      (∀ j : ℕ, ((L^[j]) p)∈S) → (∀ j : ℕ, ((L^[j]) p')∈S) →
      (∀ j : ℕ, ((L^[j]) q)∈S) → (∀ j : ℕ, ((L^[j]) q')∈S) →
      (0 < p'.1-p.1) → p'.1-p.1≤W → ‖p'.2-p.2‖≤p'.1-p.1 → ‖q'.2-q.2‖≤|q'.1-q.1| →
      (∀ j : ℕ, ‖(L^[j]) p-(L^[j]) q‖≤C*theta^j) →
      (∀ j : ℕ, ‖(L^[j]) p'-(L^[j]) q'‖≤C*theta^j) →
      0 < q'.1-q.1 ∧ p'.1-p.1≤c*(q'.1-q.1) ∧ q'.1-q.1≤c*(p'.1-p.1) := by
  let J := H*((2*M*W+2*C)/(Λ-1)+C/(1-theta))
  let K := (A*(4+(4/Λ)*J)+J)/Λ
  have hΛ := zero_lt_one.trans hJet.expander
  have hJ : 0≤J := by
    dsimp [J]
    have hh := hJet.hessian_nonneg
    have hSub₁ : 0<Λ-1 := sub_pos.mpr hJet.expander
    have hSub₂ : 0<1-theta := sub_pos.mpr ht'
    have hM₀ : 0≤M := zero_le_one.trans hM
    positivity
  have hK : 0≤K := by
    dsimp [K]
    have hh := hJet.horizontalCross_nonneg
    positivity
  refine ⟨exp (log 2+K),one_le_exp_iff.mpr (add_nonneg (log_nonneg (by norm_num)) hK),
    fun p p' q q' hp hp' hq hq' hP hSize hPC hQC hTrack hTrack' => ?_⟩
  let d := liftOrbitWidth L p p'
  let e := liftOrbitWidth L q q'
  have hD := positive_orbit_secants hL hS hJet p p' hp hp' hP hPC
  have hLower (j : ℕ) : Λ*d j≤d (j+1) := by
    have hCone := (averagedLiftDerivative_cone hL hS hJet (hp j) (hp' j)).1.1
      _ (normalizedSecant_norm (hD j).1 (hD j).2)
    change Λ*d j≤liftOrbitWidth L p p' (j+1)
    rw [(secant_expansion_and_slope hL j (hD j).1).1, mul_comm Λ]
    exact mul_le_mul_of_nonneg_left hCone.1 (hD j).1.le
  have hUpper (j : ℕ) : d (j+1)≤M*d j := by
    have hNorm := averagedLiftDerivative_norm_le hS (hp j) (hp' j) hDer
    have h := (norm_fst_le _).trans (((orbitSecantJet L p p' j).le_opNorm (liftOrbitGap L p p' j)).trans
      (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)))
    rw [orbitSecantJet_action hL,norm_liftOrbitGap_of_cone (hD j)] at h
    change ‖d (j+1)‖≤M*d j at h
    rw [Real.norm_of_nonneg (hD (j+1)).1.le] at h
    exact h
  have hGrow (j : ℕ) : Λ^j*d 0≤d j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hΛ.le).trans (hLower j)
  have hBig : ∃ j : ℕ, W≤d j := by
    have htend := (tendsto_pow_atTop_atTop_of_one_lt hJet.expander).atTop_mul_const (hD 0).1
    obtain ⟨j,hj⟩ := (htend.eventually_ge_atTop W).exists
    exact ⟨j,hj.trans (hGrow j)⟩
  let n := Nat.find hBig
  have hDn : W≤d n := Nat.find_spec hBig
  have hCap : d n≤M*W := by
    rcases Nat.eq_zero_or_pos n with hn|hn
    · rw [hn]
      exact hSize.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hM hW.le)
    · have hprev : d (n-1)<W := lt_of_not_ge (Nat.find_min hBig (show n-1<n by omega))
      have hh := (hUpper (n-1)).trans (mul_le_mul_of_nonneg_left hprev.le (zero_le_one.trans hM))
      rwa [show n-1+1=n by omega] at hh
  have hEclose (j : ℕ) : |d j-e j|≤2*C := by
    have hθ (j : ℕ) : theta^j≤1 := pow_le_one₀ ht ht'.le
    have hh₀ : |((L^[j]) p).1-((L^[j]) q).1|≤C := by
      have h := (norm_fst_le ((L^[j]) p-(L^[j]) q)).trans
        ((hTrack j).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hθ j) hC))
      simpa only [Real.norm_eq_abs] using h
    have hh₁ : |((L^[j]) p').1-((L^[j]) q').1|≤C := by
      have h := (norm_fst_le ((L^[j]) p'-(L^[j]) q')).trans
        ((hTrack' j).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hθ j) hC))
      simpa only [Real.norm_eq_abs] using h
    change |(((L^[j]) p').1-((L^[j]) p).1)-(((L^[j]) q').1-((L^[j]) q).1)|≤_
    rw [show (((L^[j]) p').1-((L^[j]) p).1)-(((L^[j]) q').1-((L^[j]) q).1)=
      (((L^[j]) p').1-((L^[j]) q').1)-(((L^[j]) p).1-((L^[j]) q).1) by ring]
    exact (abs_sub _ _).trans (by linarith only [hh₀,hh₁])
  have hnPos : 0<e n := by
    have h := (abs_le.mp (hEclose n)).2
    linarith only [h,hDn,hCW,hW]
  have hQ : 0<q'.1-q.1 := by
    by_contra! hh
    rcases lt_or_eq_of_le hh with hrev|heq
    · have hr : 0<q.1-q'.1 := by linarith only [hrev]
      have hc : ‖q.2-q'.2‖≤q.1-q'.1 := by
        rw [norm_sub_rev,←abs_of_nonneg hr.le,abs_sub_comm]
        exact hQC
      have h := (positive_orbit_secants hL hS hJet q' q hq' hq hr hc n).1
      change 0<((L^[n]) q).1-((L^[n]) q').1 at h
      change 0<((L^[n]) q').1-((L^[n]) q).1 at hnPos
      linarith only [h,hnPos]
    · have hZ : q'.2=q.2 := by
        apply sub_eq_zero.mp
        apply norm_le_zero_iff.mp
        simpa only [heq,abs_zero] using hQC
      have h : q'=q := Prod.ext (sub_eq_zero.mp heq) hZ
      have hh' : e n=0 := by dsimp [e,liftOrbitWidth,liftOrbitGap]; rw [h,sub_self]
      exact hnPos.ne' hh'
  have hQC' : ‖q'.2-q.2‖≤q'.1-q.1 := by simpa only [abs_of_nonneg hQ.le] using hQC
  have hE := positive_orbit_secants hL hS hJet q q' hq hq' hQ hQC'
  have hSum : (∑ j ∈ range n, ‖(L^[j]) p-(L^[j]) q‖)≤C/(1-theta) := by
    calc
      _ ≤ ∑ j ∈ range n, C*theta^j := sum_le_sum fun j _ => hTrack j
      _ = C*(∑ j ∈ range n, theta^j) := by rw [Finset.mul_sum]
      _ ≤ C*(1-theta)⁻¹ := mul_le_mul_of_nonneg_left (sum_geom_le_inv ht ht' n) hC
      _ = _ := by rw [div_eq_mul_inv]
  have hPair := paired_secant_log_widths hL hS hJet hRoom p p' q q' hp hp' hq hq'
    hP hPC hQ hQC' n hSum
  have hJ' : H*((d n+e n)/(Λ-1)+C/(1-theta))≤J := by
    dsimp [J]
    apply mul_le_mul_of_nonneg_left _ hJet.hessian_nonneg
    apply add_le_add_left
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hJet.expander.le)
    have hh := (abs_le.mp (hEclose n)).1
    linarith only [hCap,hh]
  have hPair' : |(log (d n)-log (e n))-(log (d 0)-log (e 0))|≤K :=
    hPair.trans (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hJ' (div_nonneg (by norm_num : (0:ℝ)≤4) hΛ.le))) hJet.horizontalCross_nonneg) hJ') hΛ.le)
  have hFinal : |log (d n)-log (e n)|≤log 2 := by
    have hl := abs_le.mp (hEclose n)
    have hB : d n≤2*e n := by linarith only [hl.2,hCW,hDn]
    have hA : e n≤2*d n := by linarith only [hl.1,hCW,hDn,hC]
    have h₁ := log_le_log (hD n).1 hB
    have h₂ := log_le_log (hE n).1 hA
    rw [log_mul (by norm_num : (2:ℝ)≠0) (hE n).1.ne'] at h₁
    rw [log_mul (by norm_num : (2:ℝ)≠0) (hD n).1.ne'] at h₂
    exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
  have hInit : |log (d 0)-log (e 0)|≤log 2+K := by
    have h := abs_sub (log (d n)-log (e n)) ((log (d n)-log (e n))-(log (d 0)-log (e 0)))
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add hFinal hPair')
  exact ⟨hQ,quotient_from_log_distance (hD 0).1 (hE 0).1 hInit⟩

theorem tracked_horizontal_secant_length {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L)
    {S : Set LiftState} (hS : Convex ℝ S) {Λ A B H : ℝ}
    (hJet : HorizontalConeJetBounds L S Λ A B H) (hRoom : 2*(A+B)≤Λ)
    {M W C theta : ℝ} (hM : 1≤M) (hDer : ∀ z∈S, ‖fderiv ℝ L z‖≤M)
    (hW : 0<W) (hC : 0≤C) (hCW : 4*C≤W) (ht : 0≤theta) (ht' : theta<1) :
    ∃ c : ℝ, 1≤c ∧ ∀ (p p' q q' : LiftState),
      (∀ j : ℕ, ((L^[j]) p)∈S) → (∀ j : ℕ, ((L^[j]) p')∈S) →
      (∀ j : ℕ, ((L^[j]) q)∈S) → (∀ j : ℕ, ((L^[j]) q')∈S) →
      (0 < p'.1-p.1) → p'.1-p.1≤W → ‖p'.2-p.2‖≤p'.1-p.1 → q'.2=q.2 →
      (∀ j : ℕ, ‖(L^[j]) p-(L^[j]) q‖≤C*theta^j) →
      (∀ j : ℕ, ‖(L^[j]) p'-(L^[j]) q'‖≤C*theta^j) →
      0 < q'.1-q.1 ∧ p'.1-p.1≤c*(q'.1-q.1) ∧ q'.1-q.1≤c*(p'.1-p.1) := by
  obtain ⟨c,hc,h⟩ := tracked_cone_secant_length hL hS hJet hRoom hM hDer hW hC hCW ht ht'
  refine ⟨c,hc,fun p p' q q' hp hp' hq hq' hP hSize hPC hEq hTrack hTrack' => ?_⟩
  exact h p p' q q' hp hp' hq hq' hP hSize hPC
    (by rw [hEq,sub_self,norm_zero]; exact abs_nonneg _) hTrack hTrack'

#print axioms tracked_cone_secant_length
#print axioms tracked_horizontal_secant_length

end
end BasinCrisis
