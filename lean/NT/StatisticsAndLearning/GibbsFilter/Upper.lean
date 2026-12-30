import NT.StatisticsAndLearning.GibbsFilter.Lower

namespace ParticleGibbs
open Finset Filter Set
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1450000

theorem predictive_square (D : Observed) {s t : ℕ} (p : Segment s t) :
    (model D).evidence s * (model D).gamma s (fun x =>
      (back D p (one_path t) x/(model D).evidence t)^2)  ≤  9*squaredOdds D s t := by
  let Zs := (model D).evidence s
  let Zt := (model D).evidence t
  let a (θ : Bool) := post D t θ/post D s θ
  let L (x : Path s) := back D p (one_path t) x
  let W (x : Path s) := (gibbs D s x).mean a
  have hs : 0<Zs := (model D).evidence_pos s
  have ht : 0<Zt := (model D).evidence_pos t
  have hQ (x : Path s) :
      L x=(gibbs D s x).mean (fun θ => backKnown D θ p (one_path t) x) := by
    have hpm := pathMass_pos D s x
    unfold Law.mean gibbs
    simp only [div_mul_eq_mul_div,←sum_div]
    apply (eq_div_iff hpm.ne').2
    rw [mul_comm]
    exact joint_back D p (one_path t) x
  have hA (θ : Bool) : marginalJoint D t θ/marginalJoint D s θ =
      a θ*(Zt/Zs) := by
    dsimp only [a,post,Zs,Zt]
    have hSn := ((model D).evidence_pos s).ne'
    have hTn := ((model D).evidence_pos t).ne'
    field_simp [hSn,hTn,(marginalJoint_pos D s θ).ne'] <;> ring
  have hPos (x : Path s) : 0  ≤  L x := by
    rw [hQ]
    exact Law.mean_nonneg _ (fun θ => (backKnown_pos D θ p x).le)
  have hUp (x : Path s) : L x  ≤  3*(Zt/Zs)*W x := by
    rw [hQ,show W x = (gibbs D s x).mean a by rfl,←Law.mean_mul]
    apply Law.mono
    intro θ
    have h := likelihood_mean_three D θ p x
    rw [hA] at h
    exact h.trans_eq (by ring)
  have hScale (x : Path s) : L x/Zt  ≤  (3/Zs)*W x := by
    rw [div_le_iff₀ ht]
    exact (hUp x).trans_eq (by ring)
  have hSq (x : Path s) : (L x/Zt)^2  ≤  (3/Zs)^2*(gibbs D s x).mean (fun θ => (a θ)^2) := by
    have hM := pow_le_pow_left₀ (div_nonneg (hPos x) ht.le) (hScale x) 2
    rw [mul_pow] at hM
    exact hM.trans (mul_le_mul_of_nonneg_left ((gibbs D s x).mean_sq_le a) (sq_nonneg _))
  have hMono := (pathLaw D s).mono hSq
  rw [Law.mean_mul,pathLaw_mean,pathLaw_mean] at hMono
  have hM :
      (model D).target s (fun x => (gibbs D s x).mean (fun θ => (a θ)^2)) =
        squaredOdds D s t := by
    unfold Scheme.target squaredOdds
    rw [evidence_from_model]
    have hId (x : Path s) :
        pathMass D s x*((gibbs D s x).mean (fun θ => (a θ)^2)) =
          ∑ θ : Bool, pathJoint D s x θ*(a θ)^2 := by
      unfold gibbs Law.mean
      rw [mul_sum]
      apply sum_congr rfl
      intro θ _
      field_simp [(pathMass_pos D s x).ne']
    simp_rw [hId]
    rw [sum_comm]
    simp_rw [←sum_mul]
    rw [sum_div]
    apply sum_congr rfl
    intro θ _
    have hE : ∑ x : Path s, pathJoint D s x θ=marginalJoint D s θ := rfl
    rw [hE]
    change marginalJoint D s θ * (a θ)^2 / Zs = _
    dsimp only [a,post,Zs,Zt]
    have hSn := ((model D).evidence_pos s).ne'
    have hTn := ((model D).evidence_pos t).ne'
    field_simp [hSn,hTn,(marginalJoint_pos D s θ).ne'] <;> ring
  rw [hM] at hMono
  unfold Scheme.target at hMono
  change (model D).gamma s (fun x => (L x/Zt)^2)/Zs  ≤  (3/Zs)^2*squaredOdds D s t at hMono
  rw [div_le_iff₀ hs] at hMono
  have hM' := mul_le_mul_of_nonneg_left hMono hs.le
  have hE : Zs*((3/Zs)^2*squaredOdds D s t*Zs)=9*squaredOdds D s t := by field_simp [hs.ne']; ring
  rw [hE] at hM'
  change Zs*(model D).gamma s (fun x => (L x/Zt)^2) ≤ _
  simpa only [mul_comm Zs] using hM'

theorem centered_predictive_square (D : Observed) {s t : ℕ} (p : Segment s t) {f : Path t → ℝ}
    (hf : ∀ x, |f x|  ≤  1) :
    (model D).evidence s * (model D).gamma s (fun x =>
      (back D p ((model D).centerTest t f) x)^2)  ≤  36*squaredOdds D s t := by
  let g := (model D).centerTest t f
  let d (x : Path t) := (f x-(model D).target t f)/2
  let Z := (model D).evidence t
  have hZ : 0<Z := (model D).evidence_pos t
  have hd (x : Path t) : |d x|  ≤  1 := by
    unfold d
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),div_le_iff₀ (by norm_num)]
    exact (abs_sub _ _).trans (by linarith [hf x,(model D).target_abs t f hf])
  have he : g=fun x => (2/Z)*d x := by
    funext x
    unfold g Scheme.centerTest d Z
    ring
  have hS (x : Path s) : (back D p g x)^2  ≤  4*(back D p (one_path t) x/Z)^2 := by
    rw [he,back_mul]
    have hh := back_abs D p hd x
    have hE := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hE
    rw [mul_pow]
    have hM := mul_le_mul_of_nonneg_left hE (sq_nonneg (2/Z))
    refine hM.trans_eq ?_
    ring
  have h := (model D).gamma_mono s hS
  rw [Scheme.gamma_mul] at h
  have h1 := mul_le_mul_of_nonneg_left h ((model D).evidence_pos s).le
  have h2 := predictive_square D p
  linarith only [h1,h2]

theorem coefficient_upper (D : Observed) (t : ℕ) (g : Path t → ℝ) {C : ℝ}
    (hzero : (model D).gamma t g=0)
    (h : ∀ {s}, 0<s → (p : Segment s t) →
      (model D).evidence s*(model D).gamma s (fun x => (back D p g x)^2)  ≤  C) :
    (model D).varianceCoefficient t g  ≤  (1+1/(model D).lo)*C*(t:ℝ) := by
  induction t with
  | zero => simp [Scheme.varianceCoefficient]
  | succ t ih =>
    let P := actualStep D t
    let q := P.q g
    have h0 : (model D).gamma t q=0 := hzero
    have ih' := ih q h0 (fun hs p => by
      have H := h hs p.snoc
      rw [back_snoc] at H
      exact H)
    have hTerm := h (Nat.succ_pos t) (Segment.empty (t+1))
    let V : ℝ := (model D).gamma (t+1) (fun x => (g x)^2)
    change (model D).evidence (t+1) * V  ≤  C at hTerm
    have hv : (model D).gamma t (P.qVariance g)  ≤  V := by
      change (model D).gamma t (P.qVariance g)  ≤  (model D).gamma t (P.q (fun x => (g x)^2))
      apply (model D).gamma_mono t
      intro x
      apply (sub_le_self _ (sq_nonneg _)).trans
      apply Law.mono
      intro mark
      have hW : 0  ≤  P.weight mark := (P.positive _).le
      have hd : P.weight mark  ≤  1 := (weight_bounds D t mark.2 mark.1.2).2
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (show (P.weight mark)^2 ≤ P.weight mark from by nlinarith only [mul_nonneg hW (sub_nonneg.2 hd)])
        (sq_nonneg _)
    have hv0 : 0  ≤  V := by
      unfold V
      rw [evidence_from_model]
      exact sum_nonneg fun x _ => mul_nonneg (pathMass_pos D _ x).le (sq_nonneg _)
    have hZ : (model D).evidence t  ≤  (model D).evidence (t+1)/(model D).lo := by
      rw [le_div_iff₀ (model D).lo_pos,mul_comm]
      exact (model D).evidence_step t
    have hA₀ := mul_le_mul_of_nonneg_left hv ((model D).evidence_pos t).le
    have hA₁ := mul_le_mul_of_nonneg_right hZ hv0
    have hA := hA₀.trans (hA₁.trans_eq (by ring :
      ((model D).evidence (t+1)/(model D).lo)*V = (1/(model D).lo)*((model D).evidence (t+1)*V)))
    have hB := mul_le_mul_of_nonneg_left hTerm (div_nonneg zero_le_one (model D).lo_pos.le)
    rw [Nat.cast_succ]
    change (model D).varianceCoefficient t q+(model D).evidence t*(model D).gamma t (P.qVariance g)+
      (model D).evidence (t+1)*V-((model D).gamma t q)^2  ≤  _
    rw [h0]
    linarith only [ih',hTerm,hA,hB]

theorem variance_upper_with_odds (D : Observed) {C : ℝ}
    (hC : ∀ s t, 0<s → s ≤ t → squaredOdds D s t  ≤  C)
    (t : ℕ) (f : Bool → Path t → ℝ) (hf : ∀ θ x, |f θ x|  ≤  1) :
    asymptoticVariance D t f  ≤  (1+1/(model D).lo)*(36*C)*(t:ℝ)+1 := by
  let f₀ := jointMean D t f
  let g := (model D).centerTest t f₀
  have hV := coefficient_upper D t g ((model D).centerTest_gamma t f₀) (C := 36*C) (by
    intro s hs p
    have hst : s ≤ t := segmentLe p
    exact (centered_predictive_square D p (jointMean_abs D t f hf)).trans
      (mul_le_mul_of_nonneg_left (hC s t hs hst) (by norm_num)))
  have hU : (model D).target t (gibbsVariance D t f)  ≤  1 := by
    rw [←pathLaw_mean]
    rw [←(pathLaw D t).mean_const 1]
    exact (pathLaw D t).mono (fun x => (gibbsVariance_bounds D t f hf x).2)
  exact add_le_add hV hU

#print axioms variance_upper_with_odds
end
end ParticleGibbs
