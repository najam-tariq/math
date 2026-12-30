import NT.StatisticsAndLearning.GibbsFilter.DataAverage
import NT.StatisticsAndLearning.GibbsFilter.Symmetry

namespace ParticleGibbs
open Finset Filter Set
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1400000

def parameterTest (w : Bool) (t : ℕ) (θ : Bool) (_ : Path t) : ℝ := if θ=w then 1 else 0

theorem parameter_jointMean (D : Observed) (t : ℕ) (w : Bool) (x : Path t) :
    jointMean D t (parameterTest w t) x=(gibbs D t x).mass w := by
  unfold jointMean Law.mean parameterTest
  simp [mul_ite]

theorem parameter_target (D : Observed) (t : ℕ) (w : Bool) :
    (model D).target t (jointMean D t (parameterTest w t))=post D t w := by
  rw [←posteriorMean_eq]
  unfold posteriorMean parameterTest post marginalJoint
  congr 1
  simp [mul_ite]

theorem back_sub (D : Observed) {s t : ℕ} (p : Segment s t) (f g : Path t → ℝ) :
    back D p (fun x => f x-g x) = fun x => back D p f x-back D p g x := by
  induction p with
  | empty => rfl
  | @cons s t p ih =>
    funext x
    simp only [back,ih,Step.q,mul_sub,Law.mean_sub]

theorem back_parameter (D : Observed) {s t : ℕ} (p : Segment s t) (w : Bool) (x : Path s) :
    pathMass D s x*back D p (fun y => (gibbs D t y).mass w) x =
      pathJoint D s x w*backKnown D w p (one_path t) x := by
  induction p with
  | empty =>
    unfold gibbs back backKnown one_path
    field_simp [(pathMass_pos D _ x).ne']
  | @cons s t p ih =>
    rw [back,q_joint]
    simp_rw [ih]
    rw [backKnown,mul_sum]
    apply sum_congr rfl
    intro y _
    simp only [pathJoint]
    ring

def component (D : Observed) {s t : ℕ} (p : Segment s t) (w : Bool) (x : Path s) : ℝ :=
  (gibbs D s x).mass w*backKnown D w p (one_path t) x/(model D).evidence t

theorem component_square (D : Observed) {s t : ℕ} (p : Segment s t) (w : Bool) :
    (model D).evidence s*(model D).gamma s (fun x => (component D p w x)^2)  ≤
      9*(post D t w)^2/post D s w := by
  let S := model D
  let Z := S.evidence s
  let T := S.evidence t
  let a := post D t w/post D s w
  have hz : 0<Z := S.evidence_pos _
  have ht : 0<T := S.evidence_pos _
  have he : marginalJoint D t w/marginalJoint D s w=a*(T/Z) := by
    unfold a post T Z S
    have hs0 := ((model D).evidence_pos s).ne'
    have ht0 := ((model D).evidence_pos t).ne'
    field_simp [hs0,ht0,(marginalJoint_pos D s w).ne']
  let m (x : Path s) := (gibbs D s x).mass w
  have hMean : S.gamma s m = marginalJoint D s w := by
    unfold S m
    rw [evidence_from_model]
    unfold marginalJoint
    apply sum_congr rfl
    intro x _
    unfold gibbs
    field_simp [(pathMass_pos D s x).ne']
  have hS (x : Path s) : (component D p w x)^2 ≤ ((3*a/Z)^2)*m x := by
    have hm : 0 ≤ m x := (gibbs D s x).nonneg _
    have hm1 : m x ≤ 1 := by
      change (gibbs D s x).mass w ≤ 1
      rw [←(gibbs D s x).total]
      exact single_le_sum (f := (gibbs D s x).mass) (fun _ _ => (gibbs D s x).nonneg _) (mem_univ _)
    have hb := likelihood_mean_three D w p x
    rw [he] at hb
    have hu : component D p w x ≤ (3*a/Z)*m x := by
      unfold component
      rw [div_le_iff₀ ht]
      have H := mul_le_mul_of_nonneg_left hb hm
      exact H.trans_eq (by field_simp [hz.ne'])
    have hp : 0 ≤ component D p w x :=
      div_nonneg (mul_nonneg hm (backKnown_pos D w p x).le) ht.le
    have hu' := pow_le_pow_left₀ hp hu 2
    rw [mul_pow] at hu'
    exact hu'.trans (mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hm (sub_nonneg.2 hm1)])
      (sq_nonneg _))
  have hS' := S.gamma_mono s hS
  rw [Scheme.gamma_mul,hMean] at hS'
  refine (mul_le_mul_of_nonneg_left hS' hz.le).trans_eq ?_
  unfold Z S a post
  field_simp [hz.ne',ht.ne',(marginalJoint_pos D s w).ne']
  ring

theorem parameter_center_back (D : Observed) {s t : ℕ} (p : Segment s t) (w : Bool) (x : Path s) :
    back D p ((model D).centerTest t (jointMean D t (parameterTest w t))) x =
      (1-post D t w)*component D p w x-post D t w*component D p (!w) x := by
  let T := (model D).evidence t
  have ht : 0<T := (model D).evidence_pos _
  have hL (θ : Bool) : back D p (fun y => (gibbs D t y).mass θ) x =
      T*component D p θ x := by
    have ht0 := ((model D).evidence_pos t).ne'
    have hx := (pathMass_pos D s x).ne'
    have h : back D p (fun y => (gibbs D t y).mass θ) x =
        (gibbs D s x).mass θ*backKnown D θ p (one_path t) x := by
      apply (mul_left_cancel₀ hx)
      rw [back_parameter]
      unfold gibbs
      field_simp [hx]
    rw [h]
    unfold component T
    field_simp [ht0]
  have hOne : (fun _ : Path t => (1:ℝ)) =
      fun y => (gibbs D t y).mass w+(gibbs D t y).mass (!w) := by
    funext y
    have h := (gibbs D t y).total
    rw [Fintype.sum_bool] at h
    cases w <;> simpa [add_comm] using h.symm
  have hAdd : ∀ (f g : Path t → ℝ),
      back D p (fun y => f y+g y)=fun y => back D p f y+back D p g y := by
    intro f g
    have he : (fun y => f y+g y)=(fun y => f y-(-1)*g y) := by funext y; ring
    rw [he,back_sub,back_mul]
    funext y
    ring
  have hC : (model D).centerTest t (jointMean D t (parameterTest w t)) =
      fun y => T⁻¹*((gibbs D t y).mass w-post D t w*(fun _ : Path t => (1:ℝ)) y) := by
    funext y
    unfold Scheme.centerTest
    rw [parameter_jointMean,parameter_target]
    change (_-_) / T = _
    ring
  rw [hC,back_mul,back_sub,back_mul,hOne,hAdd]
  dsimp only
  rw [hL w,hL (!w)]
  field_simp [ht.ne'] <;> ring

theorem parameter_resampling_bound (D : Observed) {s t : ℕ} (p : Segment s t) (w : Bool) :
    (model D).evidence s*(model D).gamma s
      (fun x => (back D p ((model D).centerTest t (jointMean D t (parameterTest w t))) x)^2)  ≤
        18*(post D t w)^2*(1/post D s w+1/post D s (!w)) := by
  let S := model D
  let Z := S.evidence s
  let b := post D t w
  have hb := post_pos D t w
  have hb1 := post_le_one D t w
  simp_rw [parameter_center_back]
  have he (x : Path s) : ((1-b)*component D p w x-b*component D p (!w) x)^2  ≤
      2*((1-b)^2*(component D p w x)^2+b^2*(component D p (!w) x)^2) := by
    nlinarith only [sq_nonneg ((1-b)*component D p w x+b*component D p (!w) x)]
  have hUp := S.gamma_mono s he
  have he' : S.gamma s (fun x => 2*((1-b)^2*(component D p w x)^2+
      b^2*(component D p (!w) x)^2)) =
      2*((1-b)^2*S.gamma s (fun x => (component D p w x)^2)+
       b^2*S.gamma s (fun x => (component D p (!w) x)^2)) := by
    have hAdd (f g : Path s → ℝ) :
        S.gamma s (fun x => f x+g x) = S.gamma s f+S.gamma s g := by
      simp only [S,evidence_from_model,mul_add,sum_add_distrib]
    rw [Scheme.gamma_mul,hAdd,Scheme.gamma_mul,Scheme.gamma_mul]
  rw [he'] at hUp
  have H := mul_le_mul_of_nonneg_left hUp (S.evidence_pos s).le
  have hW := mul_le_mul_of_nonneg_left (component_square D p w) (sq_nonneg (1-b))
  have hT := mul_le_mul_of_nonneg_left (component_square D p (!w)) (sq_nonneg b)
  change (1-b)^2*(Z*S.gamma s (fun x => (component D p w x)^2)) ≤
    (1-b)^2*(9*b^2/post D s w) at hW
  change b^2*(Z*S.gamma s (fun x => (component D p (!w) x)^2)) ≤
    b^2*(9*(post D t (!w))^2/post D s (!w)) at hT
  have hc : (1-b)^2 ≤ 1 := by
    have hz : 0 ≤ b := hb.le
    have ho : b ≤ 1 := hb1
    simpa only [one_pow] using pow_le_pow_left₀ (sub_nonneg.2 ho) (show 1-b ≤ 1 by linarith) 2
  have hd : (post D t (!w))^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (post_pos D t (!w)).le (post_le_one D t (!w)) 2
    simpa using h
  have hX := mul_le_mul_of_nonneg_right hc (show 0 ≤ 9*b^2/post D s w from
    div_nonneg (by positivity) (post_pos D s w).le)
  have hY := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 9)) (post_pos D s (!w)).le) (sq_nonneg b)
  change (Z * S.gamma s (fun x => ((1-b)*component D p w x-b*component D p (!w) x)^2)) ≤
    18*b^2*(1/post D s w+1/post D s (!w))
  calc
    _ ≤ Z*(2*((1-b)^2*S.gamma s (fun x => (component D p w x)^2) +
        b^2*S.gamma s (fun x => (component D p (!w) x)^2))) := H
    _ = 2*((1-b)^2*(Z*S.gamma s (fun x => (component D p w x)^2)) +
        b^2*(Z*S.gamma s (fun x => (component D p (!w) x)^2))) := by ring
    _ ≤ 2*(1*(9*b^2/post D s w)+b^2*(9*1/post D s (!w))) :=
      mul_le_mul_of_nonneg_left (add_le_add (hW.trans hX) (hT.trans hY)) (by norm_num)
    _ = _ := by ring

theorem parameter_final_bound (D : Observed) (t : ℕ) (w : Bool) :
    (model D).target t (gibbsVariance D t (parameterTest w t)) ≤ post D t w := by
  rw [← parameter_target]
  rw [← pathLaw_mean, ← pathLaw_mean]
  apply Law.mono
  intro x
  unfold gibbsVariance
  apply (sub_le_self _ (sq_nonneg _)).trans
  unfold jointMean
  apply Law.mono
  intro θ
  by_cases h : θ=w <;> simp [parameterTest,h]

theorem parameter_variance_envelope (D : Observed) (w : Bool) {L U A B C : ℝ}
    (hL : 0<L) (hU : 0 ≤ U) (hgap : U<2*L) (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hp : ∀ t : ℕ, A*Real.exp (-U*t) ≤ post D t w ∧
      post D t w ≤ B*Real.exp (-L*t) ∧ C ≤ post D t (!w))
    (t : ℕ) :
    asymptoticVariance D t (parameterTest w t) ≤
      ((1+1/(model D).lo)*(18*B^2*(1/A+1/C)))*(t:ℝ)*Real.exp (-(2*L-U)*t)+post D t w := by
  let f := jointMean D t (parameterTest w t)
  let g := (model D).centerTest t f
  let E := 18*B^2*(1/A+1/C)*Real.exp (-(2*L-U)*(t:ℝ))
  have hh := coefficient_upper D t g ((model D).centerTest_gamma t f) (C := E) (by
    intro s hs p
    have hst : (s:ℝ) ≤ (t:ℝ) := by exact_mod_cast segmentLe p
    have h₁ : 1/post D s w ≤ (1/A)*Real.exp (U*s) := by
      have H := one_div_le_one_div_of_le (show 0<A*Real.exp (-U*(s:ℝ)) by positivity) (hp s).1
      refine H.trans_eq ?_
      rw [show -U*(s:ℝ)=-(U*(s:ℝ)) by ring,Real.exp_neg]
      field_simp [hA.ne',(Real.exp_pos (U*(s:ℝ))).ne']
    have h₂ : 1/post D s (!w) ≤ (1/C)*Real.exp (U*s) :=
      (one_div_le_one_div_of_le hC (hp s).2.2).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity)))
    have hu := mul_le_mul_of_nonneg_left hst hU
    have hsum : 1/post D s w+1/post D s (!w) ≤ (1/A+1/C)*Real.exp (U*t) := by
      have h := add_le_add h₁ h₂
      rw [←add_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (by positivity))
    have hPb := pow_le_pow_left₀ (post_pos D t w).le (hp t).2.1 2
    have he := parameter_resampling_bound D p w
    refine he.trans ?_
    calc
      _ ≤ 18*((B*Real.exp (-L*t))^2)*((1/A+1/C)*Real.exp (U*t)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPb (by norm_num))
          hsum (by
            have h1 := post_pos D s w
            have h2 := post_pos D s (!w)
            positivity) (by positivity)
      _ = 18*B^2*(1/A+1/C)*((Real.exp (-L*(t:ℝ)))^2*Real.exp (U*(t:ℝ))) := by ring
      _ = E := by
        have hex : (Real.exp (-L*(t:ℝ)))^2*Real.exp (U*(t:ℝ)) =
            Real.exp (-(2*L-U)*(t:ℝ)) := by
          rw [←Real.exp_nat_mul,←Real.exp_add]
          congr 1
          norm_num
          ring
        rw [hex])
  have hv := parameter_final_bound D t w
  unfold asymptoticVariance
  refine (add_le_add hh hv).trans_eq ?_
  unfold E
  ring

theorem parameter_posterior_rates_false (z v : ℕ → Bool)
    (h : Tendsto (observedFrequency z) atTop (𝓝 (1/5))) :
    ∃ L U A B C : ℝ, 0<L ∧ 0 ≤ U ∧ U<2*L ∧ 0<A ∧ 0<B ∧ 0<C ∧
      ∀ t : ℕ, A*Real.exp (-U*t) ≤ post (positiveData z v) t true ∧
      post (positiveData z v) t true ≤ B*Real.exp (-L*t) ∧ C ≤ post (positiveData z v) t false := by
  let D := positiveData z v
  obtain ⟨L,U,A,B,hL,hU,hA,hB,h⟩ := exponential_odds z v h
  have hp : 0<1+B := by positivity
  refine ⟨L,max U 0,A/(1+B),B,1/(1+B),hL,le_max_right _ _,
    max_lt hU (by linarith),div_pos hA hp,hB,by positivity,?_⟩
  intro t
  have hOne : 1+odds D t ≤ 1+B := by
    have he : Real.exp (-L*(t:ℝ))≤1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le) (Nat.cast_nonneg _))
    linarith only [(h t).2,mul_le_of_le_one_right hB.le he]
  have hOld : A/(1+B)*Real.exp (-U*(t:ℝ))≤post D t true := by
    rw [post_true_fraction,mul_comm (A/(1+B)),←mul_div_assoc]
    apply div_le_div₀ (odds_pos D t).le
    · simpa [mul_comm] using (h t).1
    · linarith [odds_pos D t]
    · exact hOne
  refine ⟨(mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg hA.le hp.le)).trans hOld,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_right (le_max_left U (0:ℝ)) (Nat.cast_nonneg (α := ℝ) t)
    linarith only [hh]
  · rw [post_true_fraction]
    exact (div_le_self (odds_pos D t).le (by linarith [odds_pos D t])).trans (h t).2
  · rw [post_false_eq]
    exact one_div_le_one_div_of_le (by linarith [odds_pos D t]) hOne

theorem parameter_exponential_bound (θ : Bool) (z v : ℕ → Bool)
    (h : Tendsto (observedFrequency (fun t => wrongReading θ (z t))) atTop (𝓝 (1/5))) :
    ∃ A B L K : ℝ, 0<A ∧ 0<B ∧ 0<L ∧ 0<K ∧
      ∀ t, asymptoticVariance (positiveData z v) t (parameterTest (!θ) t) ≤
        A*(t:ℝ)*Real.exp (-K*t)+B*Real.exp (-L*t) := by
  let D := positiveData z v
  have hV : ∃ L U A B C : ℝ, 0<L ∧ 0 ≤ U ∧ U<2*L ∧ 0<A ∧ 0<B ∧ 0<C ∧
      ∀ t : ℕ, A*Real.exp (-U*t) ≤ post D t (!θ) ∧
      post D t (!θ) ≤ B*Real.exp (-L*t) ∧ C ≤ post D t θ := by
    cases θ
    · exact parameter_posterior_rates_false z v h
    · obtain ⟨L,U,A,B,C,hL,hU,hK,hA,hB,hC,hp⟩ :=
        parameter_posterior_rates_false (fun t => !(z t)) (fun t => !(v t)) h
      refine ⟨L,U,A,B,C,hL,hU,hK,hA,hB,hC,?_⟩
      intro t
      have hZ := post_complement z v t false
      have hT := post_complement z v t true
      change post (positiveData (fun i => !(z i)) (fun i => !(v i))) t true = post D t false at hZ
      change post (positiveData (fun i => !(z i)) (fun i => !(v i))) t false = post D t true at hT
      have hX := hp t
      rw [hZ,hT] at hX
      exact hX
  obtain ⟨L,U,A,B,C,hL,hU,hK,hA,hB,hC,hP⟩ := hV
  let K := 2*L-U
  let A' := (1+1/(model D).lo)*(18*B^2*(1/A+1/C))
  have hLo := (model D).lo_pos
  refine ⟨A',B,L,K,by unfold A'; positivity,hB,hL,by unfold K; linarith,?_⟩
  intro t
  have hP' (t : ℕ) := hP t
  have hP'' (t : ℕ) : A*Real.exp (-U*t) ≤ post D t (!θ) ∧
      post D t (!θ) ≤ B*Real.exp (-L*t) ∧ C ≤ post D t (!(!θ)) := by simp only [Bool.not_not]; exact hP t
  exact (parameter_variance_envelope D (!θ) hL hU hK hA hB hC hP'' t).trans (add_le_add_right (hP t).2.1 _)

theorem parameter_variance_tendsto_zero (θ : Bool) (z v : ℕ → Bool)
    (h : Tendsto (observedFrequency (fun t => wrongReading θ (z t))) atTop (𝓝 (1/5))) :
    Tendsto (fun t => asymptoticVariance (positiveData z v) t (parameterTest (!θ) t)) atTop (𝓝 0) := by
  obtain ⟨A,B,L,K,_,_,hL,hK,hB⟩ := parameter_exponential_bound θ z v h
  have h₁ : Tendsto (fun t : ℕ => (t:ℝ)*Real.exp (-K*(t:ℝ))) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 K hK).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₂ : Tendsto (fun t : ℕ => Real.exp (-L*(t:ℝ))) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero,one_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 L hL).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hUpper : Tendsto (fun t : ℕ => A*(t:ℝ)*Real.exp (-K*(t:ℝ))+B*Real.exp (-L*(t:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_assoc,mul_zero,add_zero] using (h₁.const_mul A).add (h₂.const_mul B)
  apply squeeze_zero' ?_ (Eventually.of_forall hB) hUpper
  refine Eventually.of_forall fun t => ?_
  apply ge_of_tendsto' (variance_limit (positiveData z v) t (parameterTest (!θ) t))
  intro n
  apply mul_nonneg (Nat.cast_nonneg _)
  unfold jointVariance
  exact Law.mean_nonneg _ (fun _ => sq_nonneg _)

#print axioms parameter_variance_tendsto_zero
#print axioms parameter_exponential_bound

end
end ParticleGibbs
