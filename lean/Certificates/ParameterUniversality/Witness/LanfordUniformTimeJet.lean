import Witness.LanfordSignedEndpointLimit
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor

namespace FeigenbaumTangency
open Set Function Filter
open scoped Topology
noncomputable section

/-- Derivative in one fixed direction of the time--space plane. -/
def planePartial (w : ℝ×ℝ) (H : ℝ×ℝ→ℝ) : ℝ×ℝ→ℝ :=
  fun z => fderiv ℝ H z w

private def spaceDirection : ℝ×ℝ := (0,1)
def timeDirection : ℝ×ℝ := (1,0)

theorem planePartial_smooth {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H) (w : ℝ×ℝ) :
    ContDiff ℝ shapeSmoothOrder (planePartial w H) :=
  (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp
    (hH.fderiv_right (by simp [shapeSmoothOrder]))

theorem planePartial_commute {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H)
    (a b : ℝ×ℝ) : planePartial a (planePartial b H)=planePartial b (planePartial a H) := by
  funext z
  have hD := (hH.fderiv_right (by simp [shapeSmoothOrder]) :
    ContDiff ℝ shapeSmoothOrder (fderiv ℝ H)).differentiable (by simp [shapeSmoothOrder]) z
  have ha := (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp z hD.hasFDerivAt
  have hb := (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp z hD.hasFDerivAt
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ b) ∘ fderiv ℝ H) z a =
    fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ a) ∘ fderiv ℝ H) z b
  rw [ha.fderiv,hb.fderiv]
  have h2 : (minSmoothness ℝ 2)≤ shapeSmoothOrder := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  exact (hH.contDiffAt.isSymmSndFDerivAt h2).eq a b

theorem iter_planePartial_smooth {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H)
    (a : ℝ×ℝ) (j : ℕ) : ContDiff ℝ shapeSmoothOrder (((planePartial a)^[j]) H) := by
  induction j with
  | zero => exact hH
  | succ j ih => rw [iterate_succ_apply']; exact planePartial_smooth ih a

private theorem planePartial_iter_commute {H : ℝ×ℝ→ℝ}
    (hH : ContDiff ℝ shapeSmoothOrder H) (a b : ℝ×ℝ) (j : ℕ) :
    planePartial a (((planePartial b)^[j]) H) = ((planePartial b)^[j]) (planePartial a H) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply',planePartial_commute (iter_planePartial_smooth hH b j),ih]

private theorem timeSlice_hasDerivAt {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H) (t x : ℝ) :
    HasDerivAt (fun s => H (s,x)) (planePartial timeDirection H (t,x)) t :=
  (hH.differentiable (by simp [shapeSmoothOrder]) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private theorem spaceSlice_hasDerivAt {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H) (t x : ℝ) :
    HasDerivAt (fun y => H (t,y)) (planePartial spaceDirection H (t,x)) x :=
  (hH.differentiable (by simp [shapeSmoothOrder]) (t,x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

theorem timeSlice_iteratedDeriv_eq_planePartial {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H)
    (i : ℕ) (t x : ℝ) :
    iteratedDeriv i (fun s => H (s,x)) t = ((planePartial timeDirection)^[i]) H (t,x) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    rw [iteratedDeriv_succ,iterate_succ_apply']
    rw [show iteratedDeriv i (fun s => H (s,x)) =
      fun s => ((planePartial timeDirection)^[i]) H (s,x) from funext (fun s => ih s)]
    exact (timeSlice_hasDerivAt (iter_planePartial_smooth hH timeDirection i) t x).deriv

theorem spaceSlice_iteratedDeriv_eq_planePartial {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H)
    (j : ℕ) (t x : ℝ) :
    iteratedDeriv j (fun y => H (t,y)) x = ((planePartial spaceDirection)^[j]) H (t,x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ,iterate_succ_apply']
    rw [show iteratedDeriv j (fun y => H (t,y)) =
      fun y => ((planePartial spaceDirection)^[j]) H (t,y) from funext (fun y => ih y)]
    exact (spaceSlice_hasDerivAt (iter_planePartial_smooth hH spaceDirection j) t x).deriv

private theorem iter_planePartial_commute {H : ℝ×ℝ→ℝ}
    (hH : ContDiff ℝ shapeSmoothOrder H) (a b : ℝ×ℝ) (i j : ℕ) :
    ((planePartial a)^[i]) (((planePartial b)^[j]) H) =
      ((planePartial b)^[j]) (((planePartial a)^[i]) H) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply',ih,planePartial_iter_commute (iter_planePartial_smooth hH a i) a b j]
    rw [iterate_succ_apply']

/-- Mixed time and space slice derivatives agree, including at the
endpoints of the physical old interval where full smooth germs are used. -/
theorem mixed_iteratedDeriv_time_space {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H)
    (i j : ℕ) (t x : ℝ) :
    iteratedDeriv i (fun s => iteratedDeriv j (fun y => H (s,y)) x) t =
      iteratedDeriv j (fun y => iteratedDeriv i (fun s => H (s,y)) t) x := by
  simp_rw [spaceSlice_iteratedDeriv_eq_planePartial hH j]
  rw [timeSlice_iteratedDeriv_eq_planePartial (iter_planePartial_smooth hH spaceDirection j)]
  simp_rw [timeSlice_iteratedDeriv_eq_planePartial hH i]
  rw [spaceSlice_iteratedDeriv_eq_planePartial (iter_planePartial_smooth hH timeDirection i)]
  rw [iter_planePartial_commute hH]

theorem timeSlice_deriv_smooth_in_space {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H)
    (i : ℕ) (t : ℝ) :
    ContDiff ℝ shapeSmoothOrder (fun x => iteratedDeriv i (fun s => H (s,x)) t) := by
  simp_rw [timeSlice_iteratedDeriv_eq_planePartial hH i]
  exact (iter_planePartial_smooth hH timeDirection i).comp (contDiff_const.prodMk contDiff_id)

private theorem timeTaylor_two_scalar {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f)
    {t M : ℝ} (ht : |t|≤1) (hM : 0≤M)
    (hb : ∀ s∈Icc (-1:ℝ) 1, |iteratedDeriv 3 f s|≤M) :
    |f t-(f 0 + t*deriv f 0 + (t^2/2)*iteratedDeriv 2 f 0)| ≤ M*|t|^3 := by
  let g := fun s : ℝ => f (t*s)
  have hg : ContDiff ℝ shapeSmoothOrder g := hf.comp (contDiff_const.mul contDiff_id)
  have hgc (n : ℕ) (s : ℝ) : iteratedDeriv n g s=t^n*iteratedDeriv n f (t*s) :=
    congrFun (iteratedDeriv_comp_const_mul (hf.of_le (WithTop.coe_le_coe.mpr le_top)) t) s
  have hW (n : ℕ) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      iteratedDerivWithin n g (Icc (0:ℝ) 1) s=t^n*iteratedDeriv n f (t*s) :=
    (iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
      (hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt hs).trans (hgc n s)
  have hB (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      ‖iteratedDerivWithin 3 g (Icc (0:ℝ) 1) s‖≤M*|t|^3 := by
    have hts : t*s∈Icc (-1:ℝ) 1 := by
      apply abs_le.mp
      rw [abs_mul,abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_right (abs_nonneg t) hs.2).trans ht
    rw [hW 3 s hs,Real.norm_eq_abs,abs_mul,abs_pow,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hb _ hts) (pow_nonneg (abs_nonneg t) _)
  have h3 : (3:WithTop ℕ∞)≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  have h := taylor_mean_remainder_bound (n:=2) (by norm_num : (0:ℝ)≤1)
    (hg.of_le h3).contDiffOn (by norm_num : (1:ℝ)∈Icc 0 1) hB
  have hp : taylorWithinEval g 2 (Icc (0:ℝ) 1) 0 1 =
      f 0+t*deriv f 0+(t^2/2)*iteratedDeriv 2 f 0 := by
    rw [show (2:ℕ)=((0+1)+1) by decide,taylorWithinEval_succ,taylorWithinEval_succ,
      taylor_within_zero_eval,hW (0+1) 0 (by norm_num),hW ((0+1)+1) 0 (by norm_num)]
    norm_num [g,iteratedDeriv_one,smul_eq_mul]
    ring
  rw [hp,Real.norm_eq_abs,show g 1=f t by simp [g]] at h
  exact h.trans (by norm_num; nlinarith only [mul_nonneg hM (pow_nonneg (abs_nonneg t) 3)])

/-- One cubic time remainder bound controls all spatial jets of the
slices on the entire compact old interval. -/
theorem uniform_slice_quadratic_remainder {H : ℝ×ℝ→ℝ}
    (hH : ContDiff ℝ shapeSmoothOrder H) (m : ℕ) :
    ∃ M≥0, ∀ t : ℝ, |t|≤1 →
      FiniteJetBound m (fun x => H (t,x) - (H (0,x) +
        t*deriv (fun s => H (s,x)) 0 + (t^2/2)*iteratedDeriv 2 (fun s => H (s,x)) 0))
        (Icc (-1:ℝ) 1) (M*|t|^3) := by
  let K := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let T := fun j z => |((planePartial timeDirection)^[3])
    (((planePartial spaceDirection)^[j]) H) z|
  have hT (j : ℕ) : Continuous (T j) :=
    (iter_planePartial_smooth (iter_planePartial_smooth hH spaceDirection j)
      timeDirection 3).continuous.abs
  have hB (j : Fin (m+1)) : ∃ b : ℝ, 0≤b ∧ ∀ z∈K, T j.val z≤b := by
    obtain ⟨b,hb⟩ := hK.bddAbove_image (hT j.val).continuousOn
    exact ⟨max 0 b,le_max_left _ _,fun z hz => (hb (mem_image_of_mem _ hz)).trans (le_max_right _ _)⟩
  choose b hb hbK using hB
  let M := ∑ j : Fin (m+1), b j
  have hM : 0≤M := Finset.sum_nonneg (fun j _ => hb j)
  refine ⟨M,hM,fun t ht j hj x hx => ?_⟩
  let I := fun s => iteratedDeriv j (fun y => H (s,y)) x
  have hIs : ContDiff ℝ shapeSmoothOrder I := by
    change ContDiff ℝ shapeSmoothOrder (fun s => iteratedDeriv j (fun y => H (s,y)) x)
    simp_rw [spaceSlice_iteratedDeriv_eq_planePartial hH j]
    exact (iter_planePartial_smooth hH spaceDirection j).comp (contDiff_id.prodMk contDiff_const)
  have hI3 (s : ℝ) (hs : s∈Icc (-1:ℝ) 1) : |iteratedDeriv 3 I s|≤M := by
    let k : Fin (m+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    have he : I = fun r => ((planePartial spaceDirection)^[j]) H (r,x) :=
      funext fun r => spaceSlice_iteratedDeriv_eq_planePartial hH j r x
    rw [he,timeSlice_iteratedDeriv_eq_planePartial (iter_planePartial_smooth hH spaceDirection j)]
    exact (hbK k (s,x) ⟨hs,hx⟩).trans (Finset.single_le_sum (f:=b) (fun k _ => hb k) (Finset.mem_univ k))
  have h := timeTaylor_two_scalar hIs ht hM hI3
  have hs (r : ℝ) : ContDiff ℝ shapeSmoothOrder (fun y => H (r,y)) :=
    hH.comp (contDiff_const.prodMk contDiff_id)
  let D₁ := fun y => deriv (fun s => H (s,y)) 0
  let D₂ := fun y => iteratedDeriv 2 (fun s => H (s,y)) 0
  have hD₁ : ContDiff ℝ shapeSmoothOrder D₁ := by
    change ContDiff ℝ shapeSmoothOrder (fun y => deriv (fun s => H (s,y)) 0)
    simp_rw [← iteratedDeriv_one,timeSlice_iteratedDeriv_eq_planePartial hH 1]
    exact (iter_planePartial_smooth hH timeDirection 1).comp (contDiff_const.prodMk contDiff_id)
  have hD₂ : ContDiff ℝ shapeSmoothOrder D₂ := by
    change ContDiff ℝ shapeSmoothOrder (fun y => iteratedDeriv 2 (fun s => H (s,y)) 0)
    simp_rw [timeSlice_iteratedDeriv_eq_planePartial hH 2]
    exact (iter_planePartial_smooth hH timeDirection 2).comp (contDiff_const.prodMk contDiff_id)
  have hA : ContDiff ℝ shapeSmoothOrder (fun y => H (0,y)+t*D₁ y) :=
    (hs 0).add (contDiff_const.mul hD₁)
  have hB₂ : ContDiff ℝ shapeSmoothOrder (fun y => (t^2/2)*D₂ y) := contDiff_const.mul hD₂
  have hj' : (j:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  change |iteratedDeriv j (fun y => H (t,y)-((H (0,y)+t*D₁ y)+(t^2/2)*D₂ y)) x|≤_
  rw [iteratedDeriv_fun_sub ((hs t).of_le hj').contDiffAt
        ((hA.add hB₂).of_le hj').contDiffAt,
      iteratedDeriv_fun_add (hA.of_le hj').contDiffAt (hB₂.of_le hj').contDiffAt,
      iteratedDeriv_fun_add ((hs 0).of_le hj').contDiffAt
        (((contDiff_const.mul hD₁) : ContDiff ℝ shapeSmoothOrder (fun y => t*D₁ y)).of_le hj').contDiffAt,
      iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field]
  change |I t-(I 0+t*iteratedDeriv j D₁ x+(t^2/2)*iteratedDeriv j D₂ x)|≤_
  rw [show iteratedDeriv j D₁ x=deriv I 0 by
    simpa only [iteratedDeriv_one,D₁,I] using (mixed_iteratedDeriv_time_space hH 1 j 0 x).symm,
    show iteratedDeriv j D₂ x=iteratedDeriv 2 I 0 by exact (mixed_iteratedDeriv_time_space hH 2 j 0 x).symm]
  exact h

#print axioms mixed_iteratedDeriv_time_space
#print axioms uniform_slice_quadratic_remainder
end
end FeigenbaumTangency
