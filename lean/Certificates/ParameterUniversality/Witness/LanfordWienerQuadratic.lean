import Witness.LanfordWienerVariation

namespace FeigenbaumTangency
open Set Function Filter
open scoped Topology BigOperators
noncomputable section

theorem wienerPow_difference_norm {Z W : WienerCoeffs} {R : ℝ} (hZ : ‖Z‖≤R) (hW : ‖W‖≤R)
    (n : ℕ) : ‖wienerPow Z (n+1)-wienerPow W (n+1)‖≤((n+1:ℕ):ℝ)*R^n*‖Z-W‖ := by
  have hR : 0≤R := (norm_nonneg _).trans hZ
  induction n with
  | zero =>
    change ‖wienerMul (wienerConst 1) Z-wienerMul (wienerConst 1) W‖≤_
    rw [←wienerMul_sub_right]
    have h := wienerMul_norm_le (wienerPow Z 0) (Z-W)
    simp only [wienerPow,wienerConst,wienerMonomial_norm,abs_one,one_mul] at h
    simpa only [wienerConst,pow_zero,Nat.zero_add,Nat.cast_one,one_mul] using h
  | succ n ih =>
    change ‖wienerMul (wienerPow Z (n+1)) Z-wienerMul (wienerPow W (n+1)) W‖≤_
    have he : wienerMul (wienerPow Z (n+1)) Z-wienerMul (wienerPow W (n+1)) W =
        wienerMul (wienerPow Z (n+1)-wienerPow W (n+1)) Z+
          wienerMul (wienerPow W (n+1)) (Z-W) := by
      rw [wienerMul_sub_left,wienerMul_sub_right]
      abel
    rw [he]
    have hPow : ‖wienerPow W (n+1)‖≤R^(n+1) :=
      (wienerPow_norm_le W _).trans (pow_le_pow_left₀ (norm_nonneg _) hW _)
    refine (norm_add_le _ _).trans ((add_le_add
      ((wienerMul_norm_le _ _).trans (mul_le_mul ih hZ (norm_nonneg _) (by positivity)))
      ((wienerMul_norm_le _ _).trans (mul_le_mul_of_nonneg_right hPow (norm_nonneg _)))).trans_eq ?_)
    push_cast
    rw [pow_succ' R n]
    ring

/-- Summable second-order norm weights inside the substitution disk. -/
def wienerSecondRate (R : ℝ) (n : ℕ) : ℝ :=
  ((n+1:ℕ):ℝ)*((n+2:ℕ):ℝ)*R^n

theorem wienerSecondRate_nonneg {R : ℝ} (hR : 0≤R) (n : ℕ) : 0≤wienerSecondRate R n := by
  dsimp [wienerSecondRate]; positivity

theorem wienerSecondRate_summable {R : ℝ} (hR₀ : 0≤R) (hR : R<1) :
    Summable (wienerSecondRate R) := by
  have hn : ‖R‖<1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg hR₀]
  have h₂ := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 2 hn
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 hn
  have h₀ := summable_geometric_of_lt_one hR₀ hR
  have hh := (h₂.add (h₁.mul_left (3:ℝ))).add (h₀.mul_left (2:ℝ))
  have he : wienerSecondRate R = fun n : ℕ => (n:ℝ)^2*R^n+3*((n:ℝ)^1*R^n)+2*R^n := by
    funext n
    unfold wienerSecondRate
    push_cast
    ring
  rw [he]
  exact hh

set_option maxHeartbeats 650000 in
/-- The true infinite substitution's inner derivative is Lipschitz
on every closed disk of radius strictly below one. -/
theorem wienerCompInnerDerivative_inner_lipschitz
    {H Z W : WienerCoeffs} {R : ℝ} (hZ : ‖Z‖≤R) (hW : ‖W‖≤R) (hR : R<1) :
    ‖wienerCompInnerDerivative H Z-wienerCompInnerDerivative H W‖≤
      ((∑' n, wienerSecondRate R n)*‖H‖)*‖Z-W‖ := by
  let a := fun n : ℕ => (((n+1:ℕ):ℝ)*H (n+1))
  let z := fun n : ℕ => a n • wienerPow Z n
  let w := fun n : ℕ => a n • wienerPow W n
  have hz := wienerCompInnerDerivative_terms_norm_summable H Z (hZ.trans_lt hR)
  have hw := wienerCompInnerDerivative_terms_norm_summable H W (hW.trans_lt hR)
  have hz' : Summable (fun n => ‖z n‖) := hz
  have hw' : Summable (fun n => ‖w n‖) := hw
  have hδ : Summable (fun n => ‖z n-w n‖) := by
    exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => norm_sub_le _ _) (hz'.add hw')
  have hR₀ : 0≤R := (norm_nonneg _).trans hZ
  let F := fun n => wienerSecondRate R n*‖H‖*‖Z-W‖
  have hF : Summable F :=
    ((wienerSecondRate_summable hR₀ hR).mul_right ‖H‖).mul_right ‖Z-W‖
  have hb (n : ℕ) : ‖z (n+1)-w (n+1)‖≤F n := by
    change ‖a (n+1) • wienerPow Z (n+1)-a (n+1) • wienerPow W (n+1)‖≤_
    rw [←smul_sub,norm_smul,Real.norm_eq_abs]
    have hA : |a (n+1)|≤((n+1+1:ℕ):ℝ)*‖H‖ := by
      dsimp only [a]
      rw [abs_mul,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (wiener_abs_coeff_le H _) (by positivity)
    have hD := wienerPow_difference_norm hZ hW n
    refine (mul_le_mul hA hD (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp [F,wienerSecondRate]
    push_cast
    ring
  have hδ' : Summable (fun n : ℕ => ‖z (n+1)-w (n+1)‖) := (summable_nat_add_iff 1).2 hδ
  have hs : ‖(∑' n : ℕ, (z (n+1)-w (n+1)))‖ ≤ ∑' n, F n :=
    (norm_tsum_le_tsum_norm hδ').trans (hδ'.tsum_le_tsum hb hF)
  change ‖(∑' n,z n)-(∑' n,w n)‖≤_
  rw [←hz'.of_norm.tsum_sub hw'.of_norm,hδ.of_norm.tsum_eq_zero_add]
  have he : z 0-w 0=0 := sub_self _
  rw [he,zero_add]
  exact hs.trans_eq (by dsimp [F]; rw [tsum_mul_right,tsum_mul_right])

/-- A quadratic remainder in the inner series with a common convergence
margin for both endpoints. -/
theorem wienerComp_inner_quadratic_remainder {H Z W : WienerCoeffs} {R : ℝ}
    (hZ : ‖Z‖≤R) (hW : ‖W‖≤R) (hR : R<1) :
    ‖wienerComp H W-wienerComp H Z-wienerMul (wienerCompInnerDerivative H Z) (W-Z)‖≤
      ((∑' n,wienerSecondRate R n)*‖H‖)*‖W-Z‖^2 := by
  let d := W-Z
  let γ := fun t : ℝ => Z+t • d
  let Q := wienerMul (wienerCompInnerDerivative H Z) d
  let f := fun t : ℝ => wienerComp H (γ t)-t • Q
  let M := (∑' n,wienerSecondRate R n)*‖H‖
  have hM : 0≤M := mul_nonneg (tsum_nonneg (fun n => wienerSecondRate_nonneg
    ((norm_nonneg Z).trans hZ) n)) (norm_nonneg _)
  have hDom (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖γ t‖≤R := by
    have hz : Z∈Metric.closedBall (0:WienerCoeffs) R := by simpa [Metric.mem_closedBall]
    have hw : W∈Metric.closedBall (0:WienerCoeffs) R := by simpa [Metric.mem_closedBall]
    simpa [γ,d,Metric.mem_closedBall] using
      (convex_closedBall (0:WienerCoeffs) R).add_smul_sub_mem hz hw ht
  have hD (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivWithinAt f (wienerMul (wienerCompInnerDerivative H (γ t)-wienerCompInnerDerivative H Z) d)
        (Icc (0:ℝ) 1) t := by
    have hγ : HasDerivAt γ d t := by
      simpa only [γ,id_eq,one_smul] using ((hasDerivAt_id t).smul_const d).const_add Z
    have h := (wienerComp_hasDerivAt (hasDerivAt_const t H) hγ ((hDom t ht).trans_lt hR)).sub
      ((hasDerivAt_id t).smul_const Q)
    simpa only [f,Q,wienerComp_zero_outer,zero_add,one_smul,wienerMul_sub_left] using h.hasDerivWithinAt
  have hb (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
      ‖wienerMul (wienerCompInnerDerivative H (γ t)-wienerCompInnerDerivative H Z) d‖≤M*‖d‖^2 := by
    have hclose : ‖γ t-Z‖≤‖d‖ := by
      change ‖Z+t • d-Z‖≤_
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    exact ((wienerMul_norm_le _ _).trans (mul_le_mul_of_nonneg_right
      ((wienerCompInnerDerivative_inner_lipschitz (hDom t (Ico_subset_Icc_self ht)) hZ hR).trans
        (mul_le_mul_of_nonneg_left hclose hM)) (norm_nonneg _))).trans_eq (by ring)
  have hr := norm_image_sub_le_of_norm_deriv_le_segment_01' hD hb
  have hγ₁ : γ 1=W := by dsimp [γ,d]; rw [one_smul]; abel
  have hγ₀ : γ 0=Z := by simp [γ]
  dsimp only [f] at hr
  rw [hγ₁,hγ₀,one_smul,zero_smul,sub_zero] at hr
  convert hr using 2 <;> abel

/-- The joint quadratic Taylor bound: one mixed error and one pure
inner error suffice, without an extra outer-coefficient weight. -/
theorem wienerComp_joint_quadratic_remainder {p q : WienerPair} {R : ℝ}
    (hp : ‖p.2‖≤R) (hq : ‖q.2‖≤R) (hR : R<1) :
    ‖wienerComp q.1 q.2-wienerComp p.1 p.2-wienerCompDifferential p (q-p)‖≤
      ((1/(1-R))+(∑' n,wienerSecondRate R n)*‖p.1‖)*‖q-p‖^2 := by
  rw [wienerCompDifferential_apply _ _ (hp.trans_lt hR)]
  change ‖wienerComp q.1 q.2-wienerComp p.1 p.2-
    (wienerComp (q.1-p.1) p.2+wienerMul (wienerCompInnerDerivative p.1 p.2) (q.2-p.2))‖≤_
  have he :
      wienerComp q.1 q.2-wienerComp p.1 p.2-
        (wienerComp (q.1-p.1) p.2+wienerMul (wienerCompInnerDerivative p.1 p.2) (q.2-p.2)) =
      (wienerComp (q.1-p.1) q.2-wienerComp (q.1-p.1) p.2)+
        (wienerComp p.1 q.2-wienerComp p.1 p.2-wienerMul (wienerCompInnerDerivative p.1 p.2) (q.2-p.2)) := by
    rw [wienerComp_sub_outer (hq.trans_lt hR).le]
    abel
  rw [he]
  have h₁ := wienerComp_inner_sub_norm_le (H:=q.1-p.1) hq hp hR
  have hm : 0≤1/(1-R) := by positivity [sub_pos.mpr hR]
  have hB : (∑' n, |(q.1-p.1) (n+1)|)≤‖q.1-p.1‖ := by
    rw [wiener_norm_tail_eq (q.1-p.1)]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have hF : ‖q.1-p.1‖≤‖q-p‖ := norm_fst_le (q-p)
  have hS : ‖q.2-p.2‖≤‖q-p‖ := norm_snd_le (q-p)
  have ha : ‖wienerComp (q.1-p.1) q.2-wienerComp (q.1-p.1) p.2‖ ≤ (1/(1-R))*‖q-p‖^2 :=
    (h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hB.trans hF) hm) hS
      (norm_nonneg _) (mul_nonneg hm (norm_nonneg _)))).trans_eq (by ring)
  have hb := (wienerComp_inner_quadratic_remainder (H:=p.1) hp hq hR).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hS 2)
      (mul_nonneg (tsum_nonneg (fun n => wienerSecondRate_nonneg ((norm_nonneg p.2).trans hp) n)) (norm_nonneg _)))
  exact ((norm_add_le _ _).trans (add_le_add ha hb)).trans_eq (by ring)

#print axioms wienerCompInnerDerivative_inner_lipschitz
#print axioms wienerComp_joint_quadratic_remainder
end
end FeigenbaumTangency
