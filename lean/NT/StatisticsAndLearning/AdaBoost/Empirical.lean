import NT.StatisticsAndLearning.AdaBoost.Vote

open Finset Filter Real
open scoped BigOperators Topology Function

namespace Breiman

noncomputable def cross (a b : Label → ℝ) : ℝ :=
  -(a 0*(b 1-b 2)+a 1*(b 2-b 0)+a 2*(b 0-b 1))

noncomputable def aggregate (w : Training → ℝ) (side : Bool) (g : Label) : ℝ :=
  ∑ i : Item, if group i=some g then marginal w side i else 0

noncomputable def normConst : ℝ :=
  ((pStar-(1/2-pStar))^2+((1/2-pStar)-1/2)^2+(1/2-pStar)^2)/2

theorem normConst_pos : 0 < normConst := by
  unfold normConst
  have hp : (1/2-pStar)^2 > 0 := sq_pos_of_pos (by linarith [pStar_range.2])
  linarith only [hp,sq_nonneg (pStar-(1/2-pStar)),sq_nonneg ((1/2-pStar)-1/2)]

/-- The displayed polynomial observable, with the archived sign convention. -/
noncomputable def polynomialObservable (w : Training → ℝ) : ℝ :=
  cross (aggregate w false) (aggregate w true) / normConst

theorem aggregate_joint (k l : ℕ) (side : Bool) (g : Label) :
    aggregate (joint k l) side g = activeMass (if side then l else k) g := by
  unfold aggregate
  simp_rw [marginal_joint]
  exact local_group_sum _ _

theorem aggregate_joint_fun (k l : ℕ) (side : Bool) :
    aggregate (joint k l) side = activeMass (if side then l else k) :=
  funext (aggregate_joint k l side)

theorem cross_swap (a b : Label → ℝ) : cross b a = -cross a b := by unfold cross; ring

theorem cross_rotate (a b : Label → ℝ) :
    cross (fun g => a (g+1)) (fun g => b (g+1)) = cross a b := by
  unfold cross
  simp only [show (0 : Label)+1=1 by decide,show (1 : Label)+1=2 by decide,show (2 : Label)+1=0 by decide]
  ring

theorem orderedMass_rotate (j g : Label) (p u : ℝ) :
    orderedMass (j+1) p u (g+1) = orderedMass j p u g := by
  have h₀ : ∀ a b : Label, a+1=b+1 ↔ a=b := by decide
  have h₁ : ∀ a b : Label, a+1=b+1+1 ↔ a=b+1 := by decide
  simp only [orderedMass,h₀ g j,h₁ g j]

theorem cross_phase (j : Label) (p u p' u' : ℝ) :
    cross (orderedMass (j+1) p' u') (orderedMass j p u) =
      -( (1/2)*(u-1/2) + p'*(1/2-p) + u'*(p-u)) := by
  have phase_next (k : Label) :
      cross (orderedMass (k+1+1) p' u') (orderedMass (k+1) p u) =
      cross (orderedMass (k+1) p' u') (orderedMass k p u) := by
    rw [← cross_rotate (orderedMass (k+1+1) p' u') (orderedMass (k+1) p u)]
    simp only [orderedMass_rotate]
  have a01 : (0 : Label)+1=1 := by decide
  have a12 : (1 : Label)+1=2 := by decide
  have a20 : (2 : Label)+1=0 := by decide
  have h0 : cross (orderedMass 1 p' u') (orderedMass 0 p u) =
      -((1/2)*(u-1/2)+p'*(1/2-p)+u'*(p-u)) := by
    have ho : orderedMass 0 p u 1 = u := by simpa only [a01] using orderedMass_one 0 p u
    have ht : orderedMass 0 p u 2 = 1/2 := by
      have h : (0 : Label)+2=2 := by decide
      simpa only [h] using orderedMass_two 0 p u
    have h0 : orderedMass 1 p' u' 0 = 1/2 := by
      have h : (1 : Label)+2=0 := by decide
      simpa only [h] using orderedMass_two 1 p' u'
    have h2 : orderedMass 1 p' u' 2 = u' := by simpa only [a12] using orderedMass_one 1 p' u'
    simp only [cross,orderedMass_zero,ho,ht,h0,h2]
  fin_cases j
  · change cross (orderedMass (0+1) p' u') (orderedMass 0 p u) = _
    rw [a01,h0]
  · change cross (orderedMass (1+1) p' u') (orderedMass 1 p u) = _
    simpa only [a01,a12,h0] using phase_next 0
  · change cross (orderedMass (2+1) p' u') (orderedMass 2 p u) = _
    have he := (phase_next 1).trans (show
      cross (orderedMass (1+1) p' u') (orderedMass 1 p u) = _ by
        simpa only [a01,h0] using phase_next 0)
    simpa only [a12] using he

noncomputable def middleSignal (k : ℕ) : ℝ :=
  -((1/2)*(middle k-1/2)+localError (k+1)*(1/2-localError k)+
    middle (k+1)*(localError k-middle k))/normConst

theorem signal_joint (k : ℕ) : polynomialObservable (joint (k+1) k) = middleSignal k := by
  rw [polynomialObservable,aggregate_joint_fun,aggregate_joint_fun]
  simp only [Bool.false_eq_true,if_false,if_true]
  unfold activeMass
  rw [phase_next,cross_phase]
  rfl

theorem signal_even (k : ℕ) : polynomialObservable (trajectory (2*k)) = 0 := by
  rw [trajectory_even,polynomialObservable,aggregate_joint_fun,aggregate_joint_fun]
  simp only [Bool.false_eq_true,if_false,if_true]
  have h : cross (activeMass k) (activeMass k) = 0 := by unfold cross; ring
  rw [h,zero_div]

theorem signal_odd (k : ℕ) :
    polynomialObservable (trajectory (2*k+1)) =
      (2*positiveBatch k-1)*middleSignal k := by
  rw [trajectory_odd]
  cases h : tag (spectator k)
  · simp only [h,Bool.false_eq_true,if_false,positiveBatch,mul_zero,zero_sub,neg_one_mul]
    have he := signal_joint k
    unfold polynomialObservable at he ⊢
    simp only [aggregate_joint_fun,Bool.false_eq_true,if_false,if_true] at he ⊢
    rw [cross_swap (activeMass (k+1)) (activeMass k),neg_div,he]
  · norm_num [h,positiveBatch,signal_joint]

theorem middle_tendsto :
    Tendsto middle atTop (𝓝 (1/2-pStar)) := by
  have h : Tendsto (fun _ : ℕ => (1/2 : ℝ)) atTop (𝓝 (1/2 : ℝ)) := tendsto_const_nhds
  simpa only [middle,sub_zero] using (h.sub spectator_tendsto).sub error_tendsto

theorem signal_tendsto : Tendsto middleSignal atTop (𝓝 1) := by
  have hc (r : ℝ) : Tendsto (fun _ : ℕ => r) atTop (𝓝 r) := tendsto_const_nhds
  have hs : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have h := ((((hc (1/2)).mul (middle_tendsto.sub (hc (1/2)))).add
    ((error_tendsto.comp hs).mul ((hc (1/2)).sub error_tendsto))).add
    ((middle_tendsto.comp hs).mul (error_tendsto.sub middle_tendsto))).neg.div_const normConst
  have he : -((1/2)*((1/2-pStar)-1/2)+pStar*(1/2-pStar)+
      (1/2-pStar)*(pStar-(1/2-pStar)))/normConst = 1 := by
    apply (div_eq_iff normConst_pos.ne').mpr
    unfold normConst
    ring
  rw [he] at h
  simpa only [Function.comp_apply,middleSignal] using h

noncomputable def empirical (n : ℕ) : ℝ :=
  (∑ t ∈ range n, polynomialObservable (trajectory t))/(n : ℝ)

noncomputable def signedAvg (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ range n, (2*positiveBatch k-1)*middleSignal k

theorem empirical_batch (n : ℕ) : empirical (2*n) = (1/2)*signedAvg n := by
  unfold empirical signedAvg
  rw [sum_double]
  simp only [signal_even,zero_add,signal_odd,Nat.cast_mul,Nat.cast_ofNat]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem signed_error_zero :
    Tendsto (fun n : ℕ => signedAvg n-(2*fraction n-1)) atTop (𝓝 0) := by
  have hconstant : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := ((signal_tendsto.sub hconstant).abs).cesaro
  simp only [sub_self,abs_zero] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hi (k : ℕ) : |2*positiveBatch k-1| = 1 := by unfold positiveBatch; split <;> norm_num
  have he : signedAvg n-(2*fraction n-1) =
      (n : ℝ)⁻¹ * ∑ k ∈ range n, (2*positiveBatch k-1)*(middleSignal k-1) := by
    unfold signedAvg fraction
    simp only [mul_sub,mul_one,sum_sub_distrib,sub_mul,← mul_sum,sum_const,card_range,nsmul_eq_mul]
    field_simp [hp.ne']
  rw [he,Real.norm_eq_abs,abs_mul,abs_of_nonneg (inv_nonneg.mpr hp.le)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
  calc
    _ ≤ ∑ k ∈ range n, |(2*positiveBatch k-1)*(middleSignal k-1)| := abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_mul,hi,one_mul]

theorem empirical_along {s : ℕ → ℕ} {f : ℝ} (hs : Tendsto s atTop atTop)
    (hf : Tendsto (fun n => fraction (s n)) atTop (𝓝 f)) :
    Tendsto (fun n => empirical (2*s n)) atTop (𝓝 ((1/2)*(2*f-1))) := by
  have h := ((signed_error_zero.comp hs).add ((hf.const_mul 2).sub_const 1)).const_mul (1/2)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add,empirical_batch] using h

theorem empirical_even_limit :
    Tendsto (fun n : ℕ => empirical (2*cutIndex (2*n))) atTop (𝓝 (-1/6 : ℝ)) := by
  have h := empirical_along cuts_even_atTop fraction_even_tendsto
  norm_num at h ⊢
  exact h

theorem empirical_odd_limit :
    Tendsto (fun n : ℕ => empirical (2*cutIndex (2*n+1))) atTop (𝓝 (1/6 : ℝ)) := by
  have h := empirical_along cuts_odd_atTop fraction_odd_tendsto
  norm_num at h ⊢
  exact h

#print axioms empirical_even_limit
#print axioms empirical_odd_limit

end Breiman
