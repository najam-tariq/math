import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveCocycle
import NT.DynamicalSystems.AutonomousAttractor.BaseDiophantine

namespace AutonomousStrange.BaseProjective

open Function Filter Set
open scoped Topology BigOperators
noncomputable section

theorem phaseCircle_coe_character (x : ℝ) :
    (phaseCircle (x:UnitAddCircle):ℂ)=clockCharacter x := by
  rw [phaseCircle_exp,Circle.coe_exp,clockCharacter,mul_comm]

/-- The complex chord controls distance on the unit-period additive circle. -/
theorem phaseCircle_chord_lower (x y : UnitAddCircle) :
    4*dist x y ≤ ‖(phaseCircle x:ℂ)-(phaseCircle y:ℂ)‖ := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [phaseCircle_coe_character,phaseCircle_coe_character,dist_eq_norm,← AddCircle.coe_sub,
    UnitAddCircle.norm_eq]
  have h := clockCharacter_winding_lower (u-v) (round (u-v)) (abs_sub_round _)
  have hEq : clockCharacter u-clockCharacter v =
      (clockCharacter (u-v)-1)*clockCharacter v := by
    rw [sub_mul,one_mul,← clockCharacter_add,sub_add_cancel]
  rw [hEq,norm_mul,clockCharacter_norm,mul_one]
  exact h

theorem mul_conj_sub (v w : ℂ) :
    v*(starRingEnd ℂ w)-w*(starRingEnd ℂ v) = ((-2*wedge v w:ℝ):ℂ)*Complex.I := by
  apply Complex.ext
  · simp only [wedge,Complex.sub_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero]
    ring
  · simp only [wedge,Complex.sub_im,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,add_zero]
    ring

/-- The exact chord distance between two nonzero vectors' projective phases. -/
theorem lineUnit_chord (v w : ℂ) (hv : v≠0) (hw : w≠0) :
    ‖(lineUnit v hv:ℂ)-(lineUnit w hw:ℂ)‖ =
      2*|wedge v w|/(‖v‖*‖w‖) := by
  have hvc : starRingEnd ℂ v≠0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hv
  have hwc : starRingEnd ℂ w≠0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hw
  rw [coe_lineUnit,coe_lineUnit,div_sub_div _ _ hvc hwc,mul_comm (starRingEnd ℂ v) w,mul_conj_sub,norm_div,norm_mul,norm_mul,
    Complex.norm_conj,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    Complex.norm_I,mul_one,show |(-2:ℝ)|=2 by norm_num]

/-- The determinant bound holds for the actual projective metric, including
at the tangent chart seam. -/
theorem circleLine_dist_le (v w : ℂ) (hv : v≠0) (hw : w≠0) :
    dist (circleLine v hv) (circleLine w hw) ≤ (|wedge v w|/2)/(‖v‖*‖w‖) := by
  have h := phaseCircle_chord_lower (circleLine v hv) (circleLine w hw)
  rw [phaseCircle_line,phaseCircle_line,lineUnit_chord] at h
  rw [show (|wedge v w|/2)/(‖v‖*‖w‖) = (2*|wedge v w|/(‖v‖*‖w‖))/4 by ring]
  exact (le_div_iff₀ (by norm_num : 0<(4:ℝ))).mpr (by simpa only [mul_comm] using h)

theorem circleLine_distinct (v w : ℂ) (hv : v≠0) (hw : w≠0) (h : wedge v w≠0) :
    circleLine v hv≠circleLine w hw := by
  intro he
  have he' : lineUnit v hv=lineUnit w hw := by
    rw [← phaseCircle_line,← phaseCircle_line,he]
  have hN := lineUnit_chord v w hv hw
  rw [he',sub_self,norm_zero] at hN
  have hP : 0 < 2*|wedge v w|/(‖v‖*‖w‖) :=
    div_pos (mul_pos (by norm_num) (abs_pos.mpr h))
      (mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hw))
  exact hP.ne' hN.symm

def growthLimit (p : Parameter) (θ : UnitAddCircle) (v : ℂ) (L : ℝ) : Prop :=
  Tendsto (fun n : ℕ => Real.log ‖planeOrbit p θ v n‖/(n:ℝ)) atTop (𝓝 L)

theorem orbit_norm_eventually_lower (p : Parameter) (θ : UnitAddCircle) {v : ℂ} (hv : v≠0)
    {κ L : ℝ} (hk : κ<L) (hL : growthLimit p θ v L) :
    ∀ᶠ n : ℕ in atTop, Real.exp (κ*(n:ℝ)) ≤ ‖planeOrbit p θ v n‖ := by
  filter_upwards [eventually_gt_atTop (0:ℕ),hL.eventually (lt_mem_nhds hk)] with n hn h
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hn' := norm_pos_iff.mpr (planeOrbit_ne p θ hv n)
  apply (Real.le_log_iff_exp_le hn').mp
  exact ((lt_div_iff₀ hp).mp h).le

/-- Eventual exponential vector growth gives a uniform projective contraction
bound with rate exp(-2κ), after accounting for the finite initial iterates. -/
theorem exponential_pair_of_eventual_growth (p : Parameter) (θ : UnitAddCircle) (v w : ℂ)
    (hv : v≠0) (hw : w≠0) {κ : ℝ}
    (h1 : ∀ᶠ n : ℕ in atTop, Real.exp (κ*(n:ℝ)) ≤ ‖planeOrbit p θ v n‖)
    (h2 : ∀ᶠ n : ℕ in atTop, Real.exp (κ*(n:ℝ)) ≤ ‖planeOrbit p θ w n‖) :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,
      dist (((baseReturn p)^[n]) (θ,circleLine v hv))
           (((baseReturn p)^[n]) (θ,circleLine w hw)) ≤ C*(Real.exp (-2*κ))^n := by
  let d (n : ℕ) := dist (((baseReturn p)^[n]) (θ,circleLine v hv))
    (((baseReturn p)^[n]) (θ,circleLine w hw))
  let k := Real.exp (-2*κ)
  have hk : 0<k := Real.exp_pos _
  have hd (n : ℕ) : 0≤d n := dist_nonneg
  have hEv : ∀ᶠ n : ℕ in atTop, d n ≤ (|wedge v w|/2)*k^n := by
    filter_upwards [h1,h2] with n hn₁ hn₂
    have hb := circleLine_dist_le _ _ (planeOrbit_ne p θ hv n) (planeOrbit_ne p θ hw n)
    rw [wedge_orbit] at hb
    have hEq : d n = dist (circleLine (planeOrbit p θ v n) (planeOrbit_ne p θ hv n))
        (circleLine (planeOrbit p θ w n) (planeOrbit_ne p θ hw n)) := by
      unfold d
      rw [baseReturn_planeOrbit,baseReturn_planeOrbit,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    have hProd : Real.exp (κ*(n:ℝ))^2 ≤ ‖planeOrbit p θ v n‖*‖planeOrbit p θ w n‖ := by
      rw [sq]
      exact mul_le_mul hn₁ hn₂ (Real.exp_pos _).le (norm_nonneg _)
    rw [hEq]
    refine hb.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hProd).trans_eq ?_)
    rw [← Real.exp_nat_mul]
    change |wedge v w|/2/Real.exp ((2:ℝ)*(κ*(n:ℝ)))=_
    rw [div_eq_mul_inv,← Real.exp_neg]
    congr 1
    unfold k
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  obtain ⟨N,hN⟩ := eventually_atTop.mp hEv
  let C := |wedge v w|/2 + ∑ n ∈ Finset.range N, d n/k^n
  have hC₀ : 0≤C := by
    unfold C
    exact add_nonneg (by positivity)
      (Finset.sum_nonneg fun n _ => div_nonneg (hd n) (pow_nonneg hk.le _))
  refine ⟨C,hC₀,?_⟩
  intro n
  change d n ≤ C*k^n
  by_cases hn : N≤n
  · refine (hN _ hn).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hk.le _))
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun n _ => div_nonneg (hd n) (pow_nonneg hk.le _))
  · have hMem : n ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hn)
    have hle := Finset.single_le_sum
      (f := fun j => d j/k^j) (fun j _ => div_nonneg (hd j) (pow_nonneg hk.le _)) hMem
    exact (div_le_iff₀ (pow_pos hk _)).mp (hle.trans (le_add_of_nonneg_left (by positivity)))

/-- Two positive log-norm limits imply projective contraction at rate
exp(-2κ) for each κ strictly below both limits. -/
theorem exponential_pair_of_growth (p : Parameter) (θ : UnitAddCircle) (v w : ℂ)
    (hv : v≠0) (hw : w≠0) {κ L₁ L₂ : ℝ} (hk1 : κ<L₁) (hk2 : κ<L₂)
    (h1 : growthLimit p θ v L₁) (h2 : growthLimit p θ w L₂) :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,
      dist (((baseReturn p)^[n]) (θ,circleLine v hv))
           (((baseReturn p)^[n]) (θ,circleLine w hw)) ≤ C*(Real.exp (-2*κ))^n :=
  exponential_pair_of_eventual_growth p θ v w hv hw
    (orbit_norm_eventually_lower p θ hv hk1 h1) (orbit_norm_eventually_lower p θ hw hk2 h2)

theorem irrational_multiple_ne_zero {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 0<n) :
    n • (α:UnitAddCircle)≠0 := by
  intro h
  rw [← AddCircle.coe_nsmul] at h
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mp h
  have he : (j:ℝ)=(n:ℝ)*α := by simpa only [zsmul_eq_mul,mul_one,nsmul_eq_mul] using hj
  apply hα.ne_rational j (n:ℤ)
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [Int.cast_natCast]
  exact (eq_div_iff hnR).2 (by rw [mul_comm,← he])

theorem baseReturn_first_iterate (p : Parameter) (z : Torus) (n : ℕ) :
    (((baseReturn p)^[n]) z).1 = z.1+n • (p.1:UnitAddCircle) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [iterate_succ_apply',baseReturn_phase,ih,succ_nsmul,add_comm,add_left_comm]

theorem baseReturn_first_backward (p : Parameter) (z : Torus) (n : ℕ) :
    (((baseReturn p).symm^[n]) z).1 = z.1-n • (p.1:UnitAddCircle) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    change (((baseReturn p).symm^[n]) z).1-(p.1:UnitAddCircle)=_
    rw [ih,succ_nsmul]
    abel

/-- The exact base family supplies the input type of the previously checked
response proof once two independent growing vectors are available. -/
theorem response_pair_of_eventual_growth (p : Parameter) (hα : Irrational p.1)
    (θ : UnitAddCircle) (v w : ℂ) (hv : v≠0) (hw : w≠0) (hvw : wedge v w≠0)
    {κ : ℝ} (hκ : 0 < κ)
    (h1 : ∀ᶠ n : ℕ in atTop, Real.exp (κ*(n:ℝ)) ≤ ‖planeOrbit p θ v n‖)
    (h2 : ∀ᶠ n : ℕ in atTop, Real.exp (κ*(n:ℝ)) ≤ ‖planeOrbit p θ w n‖) :
    Nonempty (SmoothResponsePair (baseReturn p) Prod.fst Prod.snd) := by
  obtain ⟨C,_,hC⟩ := exponential_pair_of_eventual_growth p θ v w hv hw h1 h2
  refine ⟨⟨(θ,circleLine v hv),(θ,circleLine w hw),circleLine_distinct v w hv hw hvw,
    Real.exp (-2*κ),C,(Real.exp_pos _).le,Real.exp_lt_one_iff.mpr (by linarith only [hκ]),hC,
    ?_,?_,?_,?_⟩⟩
  · intro n
    rw [baseReturn_first_iterate,baseReturn_first_iterate]
  · intro n
    rw [baseReturn_first_backward,baseReturn_first_backward]
  · intro n h
    rw [baseReturn_first_iterate,add_eq_left] at h
    exact irrational_multiple_ne_zero hα (Nat.succ_pos n) h
  · intro n h
    rw [baseReturn_first_backward,sub_eq_self] at h
    exact irrational_multiple_ne_zero hα (Nat.succ_pos n) h

theorem response_pair_of_growth (p : Parameter) (hα : Irrational p.1)
    (θ : UnitAddCircle) (v w : ℂ) (hv : v≠0) (hw : w≠0) (hvw : wedge v w≠0)
    {L₁ L₂ : ℝ} (hL₁ : 0<L₁) (hL₂ : 0<L₂)
    (hvG : growthLimit p θ v L₁) (hwG : growthLimit p θ w L₂) :
    Nonempty (SmoothResponsePair (baseReturn p) Prod.fst Prod.snd) := by
  let κ := min L₁ L₂ / 2
  have hκ : 0 < κ := half_pos (lt_min hL₁ hL₂)
  have hκ' : κ < min L₁ L₂ := half_lt_self (lt_min hL₁ hL₂)
  exact response_pair_of_eventual_growth p hα θ v w hv hw hvw hκ
    (orbit_norm_eventually_lower p θ hv (hκ'.trans_le (min_le_left _ _)) hvG)
    (orbit_norm_eventually_lower p θ hw (hκ'.trans_le (min_le_right _ _)) hwG)

#print axioms phaseCircle_chord_lower
#print axioms lineUnit_chord
#print axioms circleLine_dist_le
#print axioms exponential_pair_of_growth
#print axioms response_pair_of_growth

end
end AutonomousStrange.BaseProjective
