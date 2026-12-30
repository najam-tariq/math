import NT.StatisticsAndLearning.GibbsFilter.JointLimit

namespace ParticleGibbs
open Finset Filter Set
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000

def firstBit : (s : ℕ) → Path s → Bool
  | 0, _ => false
  | 1, x => x.2
  | s+2, x => firstBit (s+1) x.1

theorem first_preserve {s : ℕ} (hs : 0<s) (x : Path s) (y : Bool) :
    firstBit (s+1) (x,y)=firstBit s x := by
  cases s with
  | zero => omega
  | succ s => rfl

def initialTest (t : ℕ) (_ : Bool) (x : Path t) : ℝ := bit (firstBit t x)

theorem back_first (D : Observed) {s t : ℕ} (p : Segment s t) (h : 0<s)
    (f : Bool → ℝ) (x : Path s) :
    back D p (fun z => f (firstBit t z)) x=f (firstBit s x)*back D p (one_path t) x := by
  induction p with
  | empty => simp [back,one_path]
  | @cons s t p ih =>
    have hS : 0<s+1 := by omega
    rw [back,back]
    apply (mul_left_cancel₀ (pathMass_pos D s x).ne')
    rw [q_joint,mul_left_comm,q_joint,mul_sum]
    apply sum_congr rfl
    intro y _
    rw [ih hS (x,y),first_preserve h]
    ring

def pathLaw (D : Observed) (t : ℕ) : Law (Path t) where
  mass x := pathMass D t x / (model D).evidence t
  nonneg x := div_nonneg (pathMass_pos D t x).le ((model D).evidence_pos t).le
  total := by
    rw [←sum_div]
    have he := evidence_from_model D t (one_path t)
    simp only [one_path,mul_one] at he
    change (model D).evidence t = _ at he
    rw [←he,div_self ((model D).evidence_pos t).ne']

theorem pathLaw_mean (D : Observed) (t : ℕ) (f : Path t → ℝ) :
    (pathLaw D t).mean f=(model D).target t f := by
  unfold pathLaw Law.mean Scheme.target
  rw [evidence_from_model]
  simp_rw [div_mul_eq_mul_div,←sum_div]

theorem first_hidden_joint_ratio (D : Observed) (θ y y' : Bool) :
    pathJoint D 1 (PUnit.unit,y) θ  ≤  (11/9)*pathJoint D 1 (PUnit.unit,y') θ := by
  have hd : 0 ≤ D.direct 0 θ := by linarith [D.direct_lo 0 θ]
  have hlo := (sensor_bounds y' (D.sensor 0)).1
  have hhi := (sensor_bounds y (D.sensor 0)).2
  have hh : sensorProb y (D.sensor 0) ≤ (11/9)*sensorProb y' (D.sensor 0) := by linarith
  have he (x : Bool) : pathJoint D 1 (PUnit.unit,x) θ=(D.direct 0 θ/4)*sensorProb x (D.sensor 0) := by
    cases x <;> norm_num [pathJoint,transProb,obsWeight] <;> ring
  rw [he,he]
  exact (mul_le_mul_of_nonneg_left hh (div_nonneg hd (by norm_num))).trans_eq (by ring)

theorem first_target_bounds (D : Observed) {t : ℕ} (ht : 0<t) :
    3/14 ≤ (model D).target t (jointMean D t (initialTest t)) ∧
      (model D).target t (jointMean D t (initialTest t)) ≤ 11/14 := by
  let p := Segment.available (show 1 ≤ t by omega)
  let T (y : Bool) : ℝ :=
    ∑ θ : Bool, pathJoint D 1 (PUnit.unit,y) θ*backKnown D θ p (one_path t) (PUnit.unit,y)
  have hB (y y' : Bool) : T y ≤ (11/3)*T y' := by
    unfold T
    rw [mul_sum]
    apply sum_le_sum
    intro θ _
    have hL := mul_le_mul (first_hidden_joint_ratio D θ y y')
      (likelihood_ratio_three D θ p (PUnit.unit,y) (PUnit.unit,y'))
      (backKnown_pos D θ p _).le (mul_nonneg (by norm_num) (pathJoint_pos D 1 (PUnit.unit,y') θ).le)
    exact hL.trans_eq (by ring)
  have hP (x : Path t) : jointMean D t (initialTest t) x=bit (firstBit t x) :=
    (gibbs D t x).mean_const _
  have help (f : Path 1 → ℝ) :
      (∑ x : Path 1, f x) = f (PUnit.unit,false)+f (PUnit.unit,true) := by
    change (∑ x : PUnit × Bool, f x)=_
    rw [Fintype.sum_prod_type]
    simp [add_comm] <;> rfl
  have hE : (model D).evidence t = T false+T true := by
    unfold Scheme.evidence
    rw [←gamma_back D p,evidence_from_model,help]
    change pathMass D 1 (PUnit.unit,false)*back D p (one_path t) (PUnit.unit,false) +
      pathMass D 1 (PUnit.unit,true)*back D p (one_path t) (PUnit.unit,true) = _
    rw [joint_back,joint_back]
  have hG : (model D).gamma t (jointMean D t (initialTest t))=T true := by
    rw [funext hP]
    rw [←gamma_back D p,evidence_from_model,help]
    rw [back_first D p (by norm_num) bit,back_first D p (by norm_num) bit]
    change pathMass D 1 (PUnit.unit,false)*(0*back D p (one_path t) (PUnit.unit,false))+
      pathMass D 1 (PUnit.unit,true)*(1*back D p (one_path t) (PUnit.unit,true)) = _
    rw [zero_mul,mul_zero,zero_add,one_mul,joint_back]
  have hZ := (model D).evidence_pos t
  unfold Scheme.target
  rw [hG]
  constructor
  · rw [le_div_iff₀ hZ,hE]
    linarith only [hB false true]
  · rw [div_le_iff₀ hZ,hE]
    linarith only [hB true false]

theorem qVariance_nonneg {A B M : Type*} [Fintype M] (S : Step A B M) (h : B → ℝ) (x : A) :
    0 ≤ S.qVariance h x := by
  have hh := (S.proposal x).mean_sq_le (fun y => S.weight y*h (S.next y))
  exact sub_nonneg.2 hh

theorem coefficient_lower (D : Observed) (t : ℕ) (g : Path t → ℝ) {c : ℝ}
    (hzero : (model D).gamma t g=0)
    (h : ∀ {s}, 0<s → (p : Segment s t) →
      c ≤ (model D).evidence s*(model D).gamma s (fun x => (back D p g x)^2)) :
    c*(t:ℝ) ≤ (model D).varianceCoefficient t g := by
  induction t with
  | zero => simp [Scheme.varianceCoefficient]
  | succ t ih =>
    let q := (actualStep D t).q g
    have h0 : (model D).gamma t q=0 := hzero
    have ih' := ih q h0 (fun hs p => by
      have H := h hs p.snoc
      rw [back_snoc] at H
      exact H)
    have hTerm := h (Nat.succ_pos t) (Segment.empty (t+1))
    change c ≤ (model D).evidence (t+1)*(model D).gamma (t+1) (fun x => (g x)^2) at hTerm
    have hv : 0 ≤ (model D).gamma t ((actualStep D t).qVariance g) := by
      rw [evidence_from_model]
      exact sum_nonneg fun x _ => mul_nonneg (pathMass_pos D t x).le (qVariance_nonneg _ _ x)
    have hv' := mul_nonneg ((model D).evidence_pos t).le hv
    rw [Nat.cast_succ]
    change _ ≤ (model D).varianceCoefficient t q+
      (model D).evidence t*(model D).gamma t ((actualStep D t).qVariance g)+
      (model D).evidence (t+1)*(model D).gamma (t+1) (fun x => (g x)^2)-
      ((model D).gamma t q)^2
    rw [h0]
    linarith only [ih',hTerm,hv',sq_nonneg (0:ℝ)]

theorem first_innovation_lower (D : Observed) {s t : ℕ} (hs : 0<s) (ht : 0<t) (p : Segment s t) :
    (3/14:ℝ)^2  ≤  (model D).evidence s*(model D).gamma s (fun x =>
      (back D p ((model D).centerTest t (jointMean D t (initialTest t))) x)^2) := by
  let Z := (model D).evidence t
  let Zs := (model D).evidence s
  let μ := (model D).target t (jointMean D t (initialTest t))
  let U (x : Path s) := back D p (one_path t) x/Z
  have hU : (model D).gamma s U=1 := by
    have h := gamma_back D p (fun _ => Z⁻¹)
    change (model D).gamma s (back D p (fun _ => Z⁻¹)) = (model D).gamma t ((model D).normer t) at h
    rw [(model D).normer_exact t] at h
    have he : (fun _ : Path t => Z⁻¹)=(fun x => Z⁻¹*one_path t x) := by simp [one_path]
    rw [he,back_mul] at h
    simpa [U,div_eq_mul_inv,mul_comm] using h
  have hJ := (pathLaw D s).mean_sq_le U
  rw [pathLaw_mean,pathLaw_mean] at hJ
  change ((model D).gamma s U/Zs)^2 ≤ (model D).gamma s (fun x => (U x)^2)/Zs at hJ
  rw [hU,div_pow,one_pow,div_le_div_iff₀ (sq_pos_of_pos ((model D).evidence_pos s)) ((model D).evidence_pos s)] at hJ
  have hZs : 0<Zs := (model D).evidence_pos s
  have hSquare : 1 ≤ Zs*(model D).gamma s (fun x => (U x)^2) := by
    apply (mul_le_mul_iff_of_pos_right hZs).mp
    nlinarith only [hJ]
  have he (x : Path s) :
      back D p ((model D).centerTest t (jointMean D t (initialTest t))) x =
        (bit (firstBit s x)-μ)*U x := by
    have hP (x : Path t) : jointMean D t (initialTest t) x=bit (firstBit t x) :=
      (gibbs D t x).mean_const _
    have he : (model D).centerTest t (jointMean D t (initialTest t)) =
        fun y => (bit (firstBit t y)-μ)/Z := by
      funext y
      change (jointMean D t (initialTest t) y-μ)/Z = _
      rw [hP]
    rw [he]
    rw [back_first D p hs (fun b => (bit b-μ)/Z)]
    unfold U
    ring
  have hB := first_target_bounds D ht
  have hb (x : Path s) : (3/14:ℝ)^2*(U x)^2 ≤ ((bit (firstBit s x)-μ)*U x)^2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hh : (3/14:ℝ) ≤ |bit (firstBit s x)-μ| := by
      cases heq : firstBit s x <;> simp [heq,bit,μ] <;>
        linarith only [hB.1,hB.2,le_abs_self ((model D).target t (jointMean D t (initialTest t))),
          le_abs_self (1-(model D).target t (jointMean D t (initialTest t)))]
    simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/14) hh 2
  have hb' := (model D).gamma_mono s hb
  rw [Scheme.gamma_mul] at hb'
  have hw := mul_le_mul_of_nonneg_left hb' hZs.le
  have hw' := mul_le_mul_of_nonneg_left hSquare (sq_nonneg (3/14:ℝ))
  simp_rw [he]
  nlinarith only [hw,hw']

theorem segmentLe {s t : ℕ} (p : Segment s t) : s≤t := by
  induction p with
  | empty => exact le_rfl
  | cons p ih => exact (Nat.le_succ _).trans ih

theorem first_variance_lower (D : Observed) (t : ℕ) :
    (3/14:ℝ)^2*(t:ℝ) ≤ asymptoticVariance D t (initialTest t) := by
  let g := (model D).centerTest t (jointMean D t (initialTest t))
  have h0 : (model D).gamma t g=0 := (model D).centerTest_gamma _ _
  have hg : (3/14:ℝ)^2*(t:ℝ) ≤ (model D).varianceCoefficient t g := by
    apply coefficient_lower D t g h0
    intro s hs p
    have ht : 0<t := hs.trans_le (segmentLe p)
    exact first_innovation_lower D hs ht p
  have hG : 0 ≤ (model D).target t (gibbsVariance D t (initialTest t)) := by
    rw [←pathLaw_mean]
    apply Law.mean_nonneg
    intro x
    exact (gibbsVariance_bounds D t _ (fun θ y => by unfold initialTest; cases firstBit t y <;> norm_num [bit]) x).1
  unfold asymptoticVariance
  exact hg.trans (le_add_of_nonneg_right hG)

#print axioms first_variance_lower
end
end ParticleGibbs
