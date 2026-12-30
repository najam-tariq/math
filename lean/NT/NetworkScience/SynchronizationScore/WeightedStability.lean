import NT.NetworkScience.SynchronizationScore.Perturbation

namespace DCB
open Finset Set Filter
open scoped BigOperators Topology
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- The network vector field is globally bounded and Lipschitz.
The bounds use the sup norm; the energy estimate uses the Euclidean square. -/
theorem weightedLipschitz (ta he : E→V) (ω : V→ℝ) (a : E→ℝ) :
    LipschitzWith (4*(Fintype.card E : NNReal)*‖a‖₊) (weightedField ta he ω a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  push_cast
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun v => ?_)
  have hdrop (e : E) : ‖drop ta he x e-drop ta he y e‖≤2*‖x-y‖ := by
    rw [show drop ta he x e-drop ta he y e=(x-y) (ta e)-(x-y) (he e) by
      simp [drop]; ring]
    have ht := norm_le_pi_norm (x-y) (ta e)
    have hh := norm_le_pi_norm (x-y) (he e)
    exact (norm_sub_le _ _).trans (by linarith only [ht,hh])
  let d (e : E) : ℝ := a e*Real.sin (drop ta he x e)-a e*Real.sin (drop ta he y e)
  have hd (e : E) : ‖d e‖≤(2*‖a‖)*‖x-y‖ := by
    have h := Real.lipschitzWith_sin.dist_le_mul (drop ta he x e) (drop ta he y e)
    simp only [dist_eq_norm,NNReal.coe_one,one_mul] at h
    change ‖a e*Real.sin (drop ta he x e)-a e*Real.sin (drop ta he y e)‖≤_
    rw [←mul_sub,norm_mul]
    nlinarith only [mul_le_mul (norm_le_pi_norm a e) (h.trans (hdrop e))
      (norm_nonneg _) (norm_nonneg a)]
  change ‖weightedField ta he ω a x v-weightedField ta he ω a y v‖≤_
  have heq : weightedField ta he ω a x v-weightedField ta he ω a y v = -(divFlow ta he d v) := by
    have hh : d=(fun e=>a e*Real.sin (drop ta he x e))-(fun e=>a e*Real.sin (drop ta he y e)) := rfl
    rw [hh,divFlow_sub]
    simp [weightedField]
  rw [heq,norm_neg]
  unfold divFlow
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : E, (4*‖a‖)*‖x-y‖ := by
      refine Finset.sum_le_sum (fun e _ => (norm_sub_le _ _).trans ?_)
      have ht : ‖(if ta e=v then d e else 0)‖≤(2*‖a‖)*‖x-y‖ := by
        split_ifs
        · exact hd e
        · rw [norm_zero]; positivity
      have hh : ‖(if he e=v then d e else 0)‖≤(2*‖a‖)*‖x-y‖ := by
        split_ifs
        · exact hd e
        · rw [norm_zero]; positivity
      linarith only [ht,hh]
    _ = _ := by simp; ring

theorem weightedBound (ta he : E→V) (ω p : V→ℝ) (a : E→ℝ) :
    ‖weightedField ta he ω a p‖≤ ‖ω‖+2*Fintype.card E*‖a‖ := by
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun v => ?_)
  unfold divFlow
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : E, (2:ℝ)*‖a‖ := by
      refine Finset.sum_le_sum (fun e _ => (norm_sub_le _ _).trans ?_)
      have hs : ‖Real.sin (drop ta he p e)‖≤1 := by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
      have hae : ‖a e*Real.sin (drop ta he p e)‖≤‖a‖ := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hs).trans (norm_le_pi_norm _ _)
      have ht : ‖(if ta e=v then a e*Real.sin (drop ta he p e) else 0)‖≤‖a‖ := by
        split_ifs
        · exact hae
        · simp
      have hh : ‖(if he e=v then a e*Real.sin (drop ta he p e) else 0)‖≤‖a‖ := by
        split_ifs
        · exact hae
        · simp
      linarith only [ht,hh]
    _ = _ := by simp; ring

def WeightedSolves (ta he : E→V) (ω : V→ℝ) (a : E→ℝ) (T : ℝ) (u : ℝ→V→ℝ) : Prop :=
  ∀ t∈Icc (0:ℝ) T, HasDerivWithinAt u (weightedField ta he ω a (u t)) (Icc 0 T) t

theorem exists_weighted_solution (ta he : E→V) (ω p : V→ℝ) (a : E→ℝ) {T : ℝ} (hT : 0≤T) :
    ∃ u : ℝ→V→ℝ, u 0=p ∧ WeightedSolves ta he ω a T u := by
  let L : NNReal := ‖ω‖₊ + 2*(Fintype.card E:NNReal)*‖a‖₊
  let R : NNReal := L*T.toNNReal
  let t : Icc (0:ℝ) T := ⟨0,le_rfl,hT⟩
  have hf : IsPicardLindelof (fun _=>weightedField ta he ω a) t p R 0 L
      (4*(Fintype.card E:NNReal)*‖a‖₊) := by
    constructor
    · exact fun _ _ => (weightedLipschitz ta he ω a).lipschitzOnWith
    · exact fun _ _ => continuousOn_const
    · intro _ _ x _
      exact weightedBound ta he ω x a
    · change (L:ℝ)*max (T-0) (0-0)≤ (R:ℝ)-0
      simp [R,hT]
  exact hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem two_step_angle (ta he : E→V) (p q y : V→ℝ)
    (hp : ∀e, |drop ta he p e|≤Real.pi/3)
    (hq : vertexSq (q-p)≤(margin/2)^2) (hy : vertexSq (y-q)≤(margin/2)^2) (e : E) :
    drop ta he y e∈Icc (-angleWindow) angleWindow := by
  have hr : 0≤margin/2 := by linarith only [margin_pos]
  have h₁ := abs_le.mp (point_bound_of_vertexSq _ hr hq (ta e))
  have h₂ := abs_le.mp (point_bound_of_vertexSq _ hr hq (he e))
  have h₃ := abs_le.mp (point_bound_of_vertexSq _ hr hy (ta e))
  have h₄ := abs_le.mp (point_bound_of_vertexSq _ hr hy (he e))
  have h := abs_le.mp (hp e)
  constructor
  all_goals
    change _ ≤ _
    unfold drop margin angleWindow at *
    simp only [Pi.sub_apply] at *
  · linarith only [h.1,h₁.1,h₂.2,h₃.1,h₄.2]
  · linarith only [h.2,h₁.2,h₂.1,h₃.2,h₄.1]

private theorem weighted_work (ta he : E→V) (ω p q y : V→ℝ) (a : E→ℝ) (m : ℝ)
    (hp : ∀e, |drop ta he p e|≤Real.pi/3)
    (ha : ∀e, (1/2:ℝ)≤a e) (hq : vertexSq (q-p)≤(margin/2)^2)
    (hy : vertexSq (y-q)≤(margin/2)^2)
    (hzero : weightedField ta he ω a q=0)
    (hco : m*vertexSq (y-q)≤edgeSq ta he (y-q)) :
    (∑ v,(y-q) v*weightedField ta he ω a y v)≤
      -((Real.cos angleWindow/2)*m)*vertexSq (y-q) := by
  let z := y-q
  let g (e : E) := a e*(Real.sin (drop ta he y e)-Real.sin (drop ta he q e))
  have hω : ω=divFlow ta he (fun e=>a e*Real.sin (drop ta he q e)) :=
    sub_eq_zero.mp hzero
  have hfield : weightedField ta he ω a y= -divFlow ta he g := by
    have hg : g=(fun e=>a e*Real.sin (drop ta he y e))-(fun e=>a e*Real.sin (drop ta he q e)) := by
      funext e
      simp [g,mul_sub]
    rw [hg,divFlow_sub,hω]
    unfold weightedField
    abel
  have hz (e : E) : drop ta he z e=drop ta he y e-drop ta he q e := by
    dsimp [z]; rw [drop_sub]; rfl
  have hq' (e : E) : drop ta he q e∈Icc (-angleWindow) angleWindow :=
    two_step_angle ta he p q q hp hq (by simpa [vertexSq] using sq_nonneg (margin/2)) e
  have hj : (Real.cos angleWindow/2)*edgeSq ta he z≤∑ e,g e*drop ta he z e := by
    unfold edgeSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun e _=> ?_)
    have h := sine_work (two_step_angle ta he p q y hp hq hy e) (hq' e)
    rw [←hz e] at h
    have hmul := mul_le_mul_of_nonneg_left h (by linarith only [ha e] : (0:ℝ)≤a e)
    have hfac := mul_le_mul_of_nonneg_right (ha e)
      (mul_nonneg window_cos_pos.le (sq_nonneg (drop ta he z e)))
    dsimp [g]
    nlinarith only [hmul,hfac]
  rw [hfield]
  simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,incidence_pairing]
  have hmul := mul_le_mul_of_nonneg_left hco (div_nonneg window_cos_pos.le (show (0:ℝ)≤2 by norm_num))
  change -(∑ e,g e*drop ta he z e)≤-((Real.cos angleWindow/2)*m)*vertexSq z
  nlinarith only [hj,hmul]

theorem stable_perturbations (h k : ℕ) :
    ∃ c : ℝ, 0<c ∧
      ∀ᶠ x : (Vertex h k→ℝ)×(Arc h k→ℝ) in 𝓝 (omega h k,fun _=>1),
        (∑ v,x.1 v)=0 →
        ∃ q : Vertex h k→ℝ, vertexSq (q-truePhase h k)<(margin/2)^2 ∧
          (∀ u v, |q u-q v|<Real.pi/2) ∧ weightedField tail head x.1 x.2 q=0 ∧
          ∀ (b : Vertex h k→ℝ) (T : ℝ), 0≤T →
            (∑ v,(b-q) v)=0 → vertexSq (b-q)<(margin/2)^2 →
            (∃ u : ℝ→Vertex h k→ℝ, u 0=b ∧ WeightedSolves tail head x.1 x.2 T u) ∧
            (∀ u : ℝ→Vertex h k→ℝ, u 0=b → WeightedSolves tail head x.1 x.2 T u →
              ∀ t∈Icc 0 T, vertexSq (u t-q)≤Real.exp (-c*t)*vertexSq (b-q)) := by
  obtain ⟨m,hm,hc⟩ := network_coercivity h k
  have hr : 0<margin/2 := by linarith only [margin_pos]
  have hδ : 0<(Real.cos angleWindow/2)*m := mul_pos (div_pos window_cos_pos (by norm_num)) hm
  refine ⟨2*((Real.cos angleWindow/2)*m),by positivity,?_⟩
  let p := truePhase h k
  have hp (e : Arc h k) : |drop tail head p e|≤Real.pi/3 :=
    bounded_arc_phase h k (tail e) (head e)
  have hx := perturbation_equilibrium (tail : Arc h k→_) head p m (margin/2)
    hm hr (by linarith only [margin_pos]) hc hp
  have hw : ∀ᶠ x : (Vertex h k→ℝ)×(Arc h k→ℝ) in 𝓝 (omega h k,fun _=>1),
      ∀ e : Arc h k, (1/2:ℝ)≤x.2 e := by
    apply (eventually_all.2 (fun e : Arc h k => ?_))
    have he : Continuous (fun x : (Vertex h k→ℝ)×(Arc h k→ℝ)=>x.2 e) := by fun_prop
    exact (continuousAt_const.eventually_lt he.continuousAt (by norm_num :
      (1/2:ℝ)<((fun _ : Arc h k=> (1:ℝ)) e))).mono (fun _ h=>h.le)
  filter_upwards [hx,hw] with x hx hwa hw0
  obtain ⟨q,_,hqi,hzero⟩ := hx hw0
  refine ⟨q,hqi,?_,hzero,?_⟩
  · intro u v
    have h₁ := abs_le.mp (point_bound_of_vertexSq (q-p) hr.le hqi.le u)
    have h₂ := abs_le.mp (point_bound_of_vertexSq (q-p) hr.le hqi.le v)
    have h := abs_le.mp (bounded_arc_phase h k u v)
    change p u-p v ≥ -(Real.pi/3) ∧ p u-p v≤Real.pi/3 at h
    simp only [Pi.sub_apply,margin] at h₁ h₂
    exact abs_lt.mpr ⟨by linarith only [h₁.1,h₂.2,h.1,Real.pi_pos],
      by linarith only [h₁.2,h₂.1,h.2,Real.pi_pos]⟩
  · intro b T hT hb hclose
    refine ⟨exists_weighted_solution tail head x.1 b x.2 hT,?_⟩
    intro u h0 hu
    have hmean : (∑ v,(u 0-q) v)=0 := by rwa [h0]
    have hnear : vertexSq (u 0-q)<(margin/2)^2 := by rwa [h0]
    refine (fun t ht=> ?_)
    have hdec := exponential_decay_of_work q hδ hT (weightedField tail head x.1 x.2)
      (fun y=>sum_weightedField tail head x.1 x.2 y hw0)
      (fun y hy hz=>weighted_work tail head x.1 p q y x.2 m hp hwa hqi.le hz hzero (hc _ hy))
      hu hmean hnear t ht
    rwa [h0] at hdec

#print axioms exists_weighted_solution
#print axioms stable_perturbations

end
end DCB
