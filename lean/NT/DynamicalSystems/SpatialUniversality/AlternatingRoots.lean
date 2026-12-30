import NT.DynamicalSystems.SpatialUniversality.LiteralRoots

namespace FeigenbaumSpatial.Parameter
open Set Filter Function
open scoped Topology
noncomputable section

def signedReturn (f : ℝ→ℝ) (c : ℝ) (n : ℕ) (p : ℝ) :=
  (-1:ℝ)^n * (returned f (2^n) (p,c)-c)

def Alternating (f : ℝ→ℝ) (c p : ℝ) : Prop :=
  ∀ n : ℕ, 0<signedReturn f c n p

variable {f : ℝ→ℝ} {c b p : ℝ} {n : ℕ}

theorem signed_zero : signedReturn f c n p=0 ↔ IsPeriodicPt (family f p) (2^n) c := by
  rw [signedReturn,mul_eq_zero,or_iff_right (pow_ne_zero n (by norm_num : (-1:ℝ)≠0)),sub_eq_zero]
  rfl

theorem signed_continuous (hf : Continuous f) (c : ℝ) (n : ℕ) :
    Continuous (signedReturn f c n) :=
  continuous_const.mul (((returned_continuous hf _).comp
    (continuous_id.prodMk continuous_const)).sub continuous_const)

/-- At a zero of the old return, the next signed return has the
opposite sign in a whole parameter neighborhood, except at zeros. -/
theorem next_negative_near_zero (hf : ContDiff ℝ 1 f) (hc : deriv f c=0)
    (hp : signedReturn f c n p=0) :
    ∀ᶠ q in 𝓝 p, 0<signedReturn f c n q → signedReturn f c (n+1) q<0 := by
  obtain ⟨r,hr,ht⟩ := nearby_return_contracts hf hc (by positivity) (signed_zero.mp hp)
  filter_upwards [ht] with q hq hpos
  let T := (family f q)^[2^n]
  have hi : c∈Metric.closedBall c r := Metric.mem_closedBall_self hr.le
  have hdist : dist (T (T c)) (T c)≤1/2*dist (T c) c := by
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hq.2.dist_le_mul _ (hq.1 hi) _ hi
  rw [Real.dist_eq,Real.dist_eq] at hdist
  let u := (-1:ℝ)^n
  have hu : |u|=1 := by simp [u]
  change 0<u*(T c-c) at hpos
  have he : |T c-c|=u*(T c-c) := by
    have h := abs_of_pos hpos
    rwa [abs_mul,hu,one_mul] at h
  have hbound : |u*(T (T c)-T c)|≤1/2*(u*(T c-c)) := by
    rw [abs_mul,hu,one_mul,←he]
    exact hdist
  unfold signedReturn returned
  rw [pow_succ,pow_succ,Nat.mul_two,iterate_add_apply]
  change u*(-1)*(T (T c)-c)<0
  linarith only [hpos,(abs_le.mp hbound).1]

private theorem dyadic_exact (h : signedReturn f c (n+1) p=0)
    (hp : 0<signedReturn f c n p) : leastPeriodAt f c p=2^(n+1) := by
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (signed_zero.mp h).minimalPeriod_dvd
  rcases hk.eq_or_lt with e|e
  · exact he.trans (congrArg (fun j : ℕ => (2:ℕ)^j) e)
  · exact (hp.ne' (signed_zero.mpr (isPeriodicPt_iff_minimalPeriod_dvd.mpr
      (he ▸ pow_dvd_pow 2 (Nat.le_of_lt_succ e))))).elim

/-- Last old zero, followed by an actual doubled zero below the
alternating parameter. No monotonicity of the parameter family. -/
theorem next_exact_below_alternating (hf : ContDiff ℝ 1 f) (hc : deriv f c=0)
    (hb : Alternating f c b) (hpb : p<b) (hp : leastPeriodAt f c p=2^n) :
    ∃ t∈Ioo p b, leastPeriodAt f c t=2^(n+1) := by
  let D := signedReturn f c
  have hcont := signed_continuous hf.continuous c
  have h0 : D n p=0 := signed_zero.mpr (by rw [←hp]; exact isPeriodicPt_minimalPeriod _ _)
  let Z := Icc p b ∩ {x | D n x=0}
  have hZ : IsCompact Z := isCompact_Icc.inter_right (isClosed_eq (hcont n) continuous_const)
  obtain ⟨r,hr,hmax⟩ := hZ.exists_isGreatest ⟨p,⟨le_rfl,hpb.le⟩,h0⟩
  have hrb : r<b := lt_of_le_of_ne hr.1.2 (fun e => (hb n).ne' (e ▸ hr.2))
  have hright (x : ℝ) (hx : x∈Ioo r b) : 0<D n x := by
    by_contra! h
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc hx.2.le (hcont n).continuousOn
      (show (0:ℝ)∈Icc (D n x) (D n b) from ⟨h,(hb n).le⟩)
    exact (hx.1.trans_le hy.1).not_ge (hmax (show y∈Z from
      ⟨⟨hr.1.1.trans (hx.1.le.trans hy.1),hy.2⟩,he⟩))
  have he := next_negative_near_zero hf hc (show signedReturn f c n r=0 from hr.2)
  obtain ⟨q,hq,hneg⟩ := ((show ∀ᶠ q in 𝓝[>] r, q∈Ioo r b from Ioo_mem_nhdsGT hrb).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨t,ht,ht0⟩ := intermediate_value_Ioo hq.2.le (hcont (n+1)).continuousOn
    (show (0:ℝ)∈Ioo (D (n+1) q) (D (n+1) b) from ⟨hneg (hright _ hq),hb _⟩)
  have hrt : r<t := hq.1.trans ht.1
  exact ⟨t,⟨hr.1.1.trans_lt hrt,ht.2⟩,dyadic_exact ht0 (hright _ ⟨hrt,ht.2⟩)⟩

#print axioms next_negative_near_zero
#print axioms next_exact_below_alternating
end
end FeigenbaumSpatial.Parameter
