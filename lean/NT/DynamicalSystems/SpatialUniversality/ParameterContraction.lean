import Mathlib

namespace FeigenbaumSpatial.Parameter

open Set Filter Function
open scoped Topology NNReal

def family (f : ℝ → ℝ) (p x : ℝ) : ℝ := p*f x

def returned (f : ℝ → ℝ) (d : ℕ) (z : ℝ×ℝ) : ℝ := (family f z.1)^[d] z.2

lemma returned_succ (f : ℝ → ℝ) (d : ℕ) (z : ℝ×ℝ) :
    returned f (d+1) z=z.1*f (returned f d z) := by
  simp only [returned,Function.iterate_succ_apply',family]

noncomputable def returnSlope (f : ℝ → ℝ) : ℕ → ℝ×ℝ → ℝ
  | 0,_ => 1
  | d+1,z => (z.1*deriv f (returned f d z))*returnSlope f d z

lemma returned_continuous {f : ℝ → ℝ} (hf : Continuous f) (d : ℕ) :
    Continuous (returned f d) := by
  induction d with
  | zero => exact continuous_snd
  | succ d ih =>
    rw [show returned f (d+1)=(fun z => z.1*f (returned f d z)) from funext (returned_succ f d)]
    exact continuous_fst.mul (hf.comp ih)

lemma returnSlope_continuous {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (d : ℕ) :
    Continuous (returnSlope f d) := by
  induction d with
  | zero => exact continuous_const
  | succ d ih =>
    exact (continuous_fst.mul (hf.continuous_deriv_one.comp
      (returned_continuous hf.continuous d))).mul ih

lemma returned_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (d : ℕ) (p x : ℝ) :
    HasDerivAt ((family f p)^[d]) (returnSlope f d (p,x)) x := by
  induction d with
  | zero => exact hasDerivAt_id x
  | succ d ih =>
    have houter := (hf.differentiable (by norm_num) ((family f p)^[d] x)).hasDerivAt
    have hG := (houter.const_mul p).comp x ih
    have he : (fun y => p*f y) ∘ (family f p)^[d]=(family f p)^[d+1] := by
      funext y
      exact (Function.iterate_succ_apply' (family f p) d y).symm
    rw [he] at hG
    exact hG

lemma returnSlope_zero_at_critical {f : ℝ → ℝ} {c : ℝ} (hc : deriv f c=0)
    {d : ℕ} (hd : d>0) (p : ℝ) : returnSlope f d (p,c)=0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => simp [returnSlope,returned,hc]
    | succ d =>
      change (p*deriv f (returned f (d+1) (p,c)))*returnSlope f (d+1) (p,c)=0
      rw [ih (Nat.succ_pos d),mul_zero]

/-- Near a superstable period-d parameter, its return maps a common
closed interval around the critical point into itself, with the same
contraction constant throughout that parameter neighborhood. -/
theorem nearby_return_contracts {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {c p₀ : ℝ}
    (hc : deriv f c=0) {d : ℕ} (hd : 0<d) (hper : IsPeriodicPt (family f p₀) d c) :
    ∃ r>0, ∀ᶠ p in 𝓝 p₀,
      MapsTo ((family f p)^[d]) (Metric.closedBall c r) (Metric.closedBall c r) ∧
        LipschitzOnWith (1/2:ℝ≥0) ((family f p)^[d]) (Metric.closedBall c r) := by
  let D := returnSlope f d
  have hD : Continuous D := returnSlope_continuous hf d
  have hD₀ : D (p₀,c)=0 := returnSlope_zero_at_critical hc hd p₀
  have ht : ∀ᶠ z in 𝓝 (p₀,c), ‖D z‖<1/2 := by
    have ht' := (hD.continuousAt (x:=(p₀,c))).norm.tendsto
    rw [hD₀,norm_zero] at ht'
    exact ht'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp ht
  let r := ε/2
  have hr : 0<r := half_pos hε
  have hrε : r<ε := half_lt_self hε
  have hn₁ : ∀ᶠ p in 𝓝 p₀, p∈Metric.ball p₀ r := Metric.ball_mem_nhds _ hr
  have hn₂ : ∀ᶠ p in 𝓝 p₀, (family f p)^[d] c∈Metric.ball c (r/2) := by
    have hret := (returned_continuous hf.continuous d).comp
      (continuous_id.prodMk (continuous_const (y:=c)))
    have hret' : Continuous (fun p => (family f p)^[d] c) := hret
    have ht' := hret'.continuousAt (x:=p₀) |>.tendsto
    change (family f p₀)^[d] c=c at hper
    rw [hper] at ht'
    exact ht'.eventually (Metric.ball_mem_nhds _ (half_pos hr))
  refine ⟨r,hr,?_⟩
  filter_upwards [hn₁,hn₂] with p hp hctr
  let S := Metric.closedBall c r
  have hbound : ∀ x∈S, ‖D (p,x)‖₊≤(1/2:ℝ≥0) := by
    intro x hx
    have hmem : (p,x)∈Metric.ball (p₀,c) ε := by
      change dist x c≤r at hx
      rw [Metric.mem_ball, Prod.dist_eq,max_lt_iff]
      exact ⟨(Metric.mem_ball.mp hp).trans hrε,hx.trans_lt hrε⟩
    exact_mod_cast (show ‖D (p,x)‖≤(1/2:ℝ) from (hball hmem).le)
  have hL : LipschitzOnWith (1/2:ℝ≥0) ((family f p)^[d]) S :=
    (convex_closedBall c r).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x _ => (returned_hasDerivAt hf d p x).hasDerivWithinAt) hbound
  refine ⟨?_,hL⟩
  intro x hx
  have hxc := hL.dist_le_mul x hx c (Metric.mem_closedBall_self hr.le)
  change dist x c≤r at hx
  have hc' : dist ((family f p)^[d] c) c<r/2 := hctr
  apply Metric.mem_closedBall.mpr
  have htri := dist_triangle ((family f p)^[d] x) ((family f p)^[d] c) c
  norm_num at hxc
  linarith only [hx,hxc,hc',htri]

lemma iterate_dist_le_pow {f : ℝ → ℝ} {S : Set ℝ} {C : ℝ≥0}
    (hm : MapsTo f S S) (hL : LipschitzOnWith C f S)
    (n : ℕ) {x y : ℝ} (hx : x∈S) (hy : y∈S) :
    dist (f^[n] x) (f^[n] y) ≤ (C:ℝ)^n*dist x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (hL.dist_le_mul _ (hm.iterate n hx) _ (hm.iterate n hy)).trans
      (mul_le_mul_of_nonneg_left ih C.coe_nonneg)

/-- Periodic points of a strict contraction on an invariant set are fixed
points, including without completeness of the ambient set. -/
theorem periodic_of_local_contraction_is_fixed {f : ℝ → ℝ} {S : Set ℝ} {C : ℝ≥0}
    (hm : MapsTo f S S) (hL : LipschitzOnWith C f S) (hC : C<1)
    {c : ℝ} (hc : c∈S) {n : ℕ} (hn : 0<n) (hper : IsPeriodicPt f n c) :
    f c=c := by
  have hper' : f^[n] c=c := hper
  have h2 : f^[n] (f c)=f c := by
    calc
      _ = f^[n+1] c := (Function.iterate_succ_apply f n c).symm
      _ = f (f^[n] c) := Function.iterate_succ_apply' f n c
      _ = _ := congrArg f hper'
  have hle := iterate_dist_le_pow hm hL n hc (hm hc)
  rw [hper',h2] at hle
  have hpow : (C:ℝ)^n<1 := pow_lt_one₀ C.coe_nonneg (by exact_mod_cast hC) (Nat.ne_of_gt hn)
  have hz : dist c (f c)=0 := by
    by_contra hne
    have hpos : 0<dist c (f c) := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
    exact (not_lt_of_ge hle) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hpow hpos)
  exact (dist_eq_zero.mp hz).symm

/-- Any periodic critical orbit at a nearby parameter must return after
d steps, so its least period cannot exceed the superstable reference
period d. -/
theorem nearby_periodic_critical_returns {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {c p₀ : ℝ}
    (hc : deriv f c=0) {d : ℕ} (hd : 0<d) (hper : IsPeriodicPt (family f p₀) d c) :
    ∀ᶠ p in 𝓝 p₀, ∀ n>0, IsPeriodicPt (family f p) n c →
      IsPeriodicPt (family f p) d c := by
  obtain ⟨r,hr,htrap⟩ := nearby_return_contracts hf hc hd hper
  filter_upwards [htrap] with p hp
  intro n hn hnper
  exact periodic_of_local_contraction_is_fixed hp.1 hp.2 (by norm_num)
    (Metric.mem_closedBall_self hr.le) hn (hnper.iterate d)

#print axioms nearby_periodic_critical_returns

end FeigenbaumSpatial.Parameter
