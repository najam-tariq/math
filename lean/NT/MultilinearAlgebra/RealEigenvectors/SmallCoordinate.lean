import NT.MultilinearAlgebra.RealEigenvectors.ApproximationCharts
import NT.MultilinearAlgebra.RealEigenvectors.CoefficientMass

open MvPolynomial Filter
open scoped BigOperators Topology

namespace Qi.RealConstruction

section ProductBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem jet_mul_bound {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfa : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f x‖ ≤ a)
    (hgb : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k g x‖ ≤ b) {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun z => f z*g z) x‖ ≤ 4*a*b := by
  apply (norm_iteratedFDeriv_mul_le hf hg x (n := k) (by exact_mod_cast hk)).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*a*b := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      gcongr
      · exact hfa i (hi'.trans hk)
      · exact hgb (k-i) ((Nat.sub_le _ _).trans hk)
    _ = (2:ℝ)^k*a*b := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      norm_num
    _ ≤ _ := by
      have h₂ : (2:ℝ)^k ≤ 4 := by interval_cases k <;> norm_num
      gcongr

theorem jet_product_bound {ι : Type*} (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (x : E) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hbound : ∀ i ∈ s, ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ a i)
    {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun z => ∏ i ∈ s, f i z) x‖ ≤ (4:ℝ)^s.card * ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp [iteratedFDeriv_succ_const,norm_iteratedFDeriv_zero]
  | insert i s hi ih =>
    have his (j) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have hsi := Finset.mem_insert_self i s
    simp only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    have hsmooth : ContDiff ℝ 2 (fun z => ∏ j ∈ s, f j z) :=
      contDiff_prod fun j hj => hf j (his j hj)
    have hprod : 0 ≤ (4:ℝ)^s.card * ∏ j ∈ s, a j := by
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j hj => ha j (his j hj))
    have hsmall (l : ℕ) (hl : l ≤ 2) :
        ‖iteratedFDeriv ℝ l (fun z => ∏ j ∈ s, f j z) x‖ ≤
          (4:ℝ)^s.card * ∏ j ∈ s, a j :=
      ih (fun j hj => hf j (his j hj)) (fun j hj => ha j (his j hj))
        (fun j hj => hbound j (his j hj)) hl
    exact (jet_mul_bound (hf i hsi) hsmooth x (ha i hsi) hprod (hbound i hsi) hsmall hk).trans
      (le_of_eq (by rw [pow_succ]; ring))

end ProductBounds

theorem jet_coordinate_pow (i : Fin 3) (x : R3) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1)
    (hx : |x i| ≤ r) {n m k : ℕ} (hn : n ≤ m) (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y : R3 => (y i)^n) x‖ ≤ ((m:ℝ)+1)^2*r^(n-2) := by
  let L : R3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simpa [L] using norm_le_pi_norm z i
  have hs : ContDiff ℝ 2 (fun t : ℝ => t^n) := contDiff_id.pow n
  have he : (fun y : R3 => (y i)^n) = (fun t : ℝ => t^n) ∘ L := rfl
  rw [he,L.iteratedFDeriv_comp_right hs x (by exact_mod_cast hk)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  have hprod : (∏ _ : Fin k, ‖L‖) ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) hL
  calc
    _ ≤ ‖iteratedFDeriv ℝ k (fun t : ℝ => t^n) (x i)‖*1 :=
      mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_one,norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_pow,Real.norm_eq_abs,
        abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_pow]
      have hc : (n.descFactorial k : ℝ) ≤ (n:ℝ)^k := by exact_mod_cast n.descFactorial_le_pow k
      have hm : (n:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (hn.trans (Nat.le_succ m))
      have hcp := (hc.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hm k)).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _) : (1:ℝ) ≤ (m:ℝ)+1) hk)
      have hv := (pow_le_pow_left₀ (abs_nonneg _) hx (n-k)).trans
        (pow_le_pow_of_le_one h₀ h₁ (Nat.sub_le_sub_left hk n))
      exact mul_le_mul hcp hv (pow_nonneg (abs_nonneg _) _) (by positivity)

private noncomputable def liftedExponent {i : Fin 3} (m : ℕ)
    (s : ChartIndex i →₀ ℕ) (j : Fin 3) : ℕ :=
  if h : j=i then m-s.degree else s ⟨j,h⟩

private theorem eval_lifted_term {i : Fin 3} (m : ℕ) (s : ChartIndex i →₀ ℕ) (c : ℝ) :
    (fun x : R3 => eval x (X i^(m-s.degree)*rename Subtype.val (monomial s c))) =
      fun x => c*∏ j, (x j)^liftedExponent m s j := by
  funext x
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,show liftedExponent m s i=m-s.degree from dif_pos rfl]
  simp only [map_mul,map_pow,eval_X,eval_rename,eval_monomial,Finsupp.prod,Function.comp_apply,
    liftedExponent]
  have he (j : ChartIndex i) :
      (if h : j.val=i then m-s.degree else s ⟨j.val,h⟩)=s j := dif_neg j.property
  simp_rw [he]
  have hprod :
      (∏ j ∈ s.support, x j.val ^ s j) = ∏ j : ChartIndex i, x j.val ^ s j := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro j _ hj
    simp [Finsupp.notMem_support_iff.mp hj]
  rw [hprod]
  ring

/-- The off-box bound on the actual chart-lift polynomial through order two.
The sixth power is a sufficient polynomial loss from three uses of a
uniform coordinate bound; no quotient by the small coordinate is taken. -/
theorem chartLift_small_coord_c2 {i : Fin 3} {m : ℕ} (p : ChartPolynomial i)
    (hp : p.totalDegree ≤ m) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {x : R3} (hbox : ∀ j, |x j| ≤ 1) (hi : |x i| ≤ r) {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y : R3 => eval y (chartLift m p)) x‖ ≤
      64*((m:ℝ)+1)^6 * coeffMass p * r^(m-p.totalDegree-2) := by
  let M : ℝ := ((m:ℝ)+1)^2
  let T (s : ChartIndex i →₀ ℕ) (y : R3) := ∏ j, (y j)^liftedExponent m s j
  have hsmooth (s : ChartIndex i →₀ ℕ) : ContDiff ℝ 2 (T s) :=
    contDiff_prod fun j _ => (contDiff_apply ℝ ℝ j).pow _
  have heq : (fun y : R3 => eval y (chartLift m p)) =
      fun y => ∑ s ∈ p.support, p.coeff s*T s y := by
    funext y
    rw [chartLift,map_sum]
    apply Finset.sum_congr rfl
    intro s _
    exact congrFun (eval_lifted_term m s (p.coeff s)) y
  rw [heq,iteratedFDeriv_fun_sum_apply (f := fun s y => p.coeff s*T s y)
    (fun s _ => (contDiff_const.mul (hsmooth s)).contDiffAt.of_le (by exact_mod_cast hk))]
  apply (norm_sum_le _ _).trans
  have hterm (s : ChartIndex i →₀ ℕ) (hs : s ∈ p.support) :
      ‖iteratedFDeriv ℝ k (T s) x‖ ≤ 64*((m:ℝ)+1)^6*r^(m-p.totalDegree-2) := by
    let e := liftedExponent m s
    let A (j : Fin 3) := M*(if j=i then r^(m-s.degree-2) else 1)
    have hd : s.degree ≤ p.totalDegree := le_totalDegree hs
    have hbound (j : Fin 3) (l : ℕ) (hl : l ≤ 2) :
        ‖iteratedFDeriv ℝ l (fun y : R3 => (y j)^e j) x‖ ≤ A j := by
      by_cases hj : j=i
      · subst j
        simpa [A,e,liftedExponent,M] using jet_coordinate_pow i x hr hr' hi
          (Nat.sub_le m s.degree) hl
      · have hjd : s ⟨j,hj⟩ ≤ s.degree := by
          rw [Finsupp.degree_eq_sum]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        simpa [A,e,liftedExponent,hj,M] using jet_coordinate_pow j x zero_le_one le_rfl (hbox j)
          (hjd.trans (hd.trans hp)) hl
    have hB := jet_product_bound Finset.univ (fun j (y : R3) => (y j)^e j)
      (fun j _ => (contDiff_apply ℝ ℝ j).pow _) x A
      (fun j _ => mul_nonneg (by positivity) (by split <;> positivity)) (fun j _ => hbound j) hk
    apply hB.trans
    have hprod : (∏ j, A j) = M^3*r^(m-s.degree-2) := by
      simp only [A,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_ite_eq',
        Finset.mem_univ,if_true]
    rw [hprod,Finset.card_univ,Fintype.card_fin]
    have hpow : r^(m-s.degree-2) ≤ r^(m-p.totalDegree-2) :=
      pow_le_pow_of_le_one hr hr' (Nat.sub_le_sub_right (Nat.sub_le_sub_left hd _) _)
    rw [← mul_assoc]
    change 4^3*(((m:ℝ)+1)^2)^3*r^(m-s.degree-2) ≤ _
    rw [← pow_mul]
    norm_num
    gcongr
  rw [coeffMass_eq,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s hs
  have hs' : ContDiffAt ℝ k (T s) x :=
    (hsmooth s).contDiffAt.of_le (by exact_mod_cast hk)
  change ‖iteratedFDeriv ℝ k (fun y => p.coeff s • T s y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hs',norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |p.coeff s| * (64*((m:ℝ)+1)^6*r^(m-p.totalDegree-2)) :=
      mul_le_mul_of_nonneg_left (hterm s hs) (abs_nonneg _)
    _ = _ := by ring

/-- The contribution of the homogenized chart truncation tends to zero
through order two whenever the selected coordinate is bounded away from 1. -/
theorem chartLift_trunc_small_uniform_c2 {i : Fin 3} (U V : ChartPolynomial i)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ x : R3, (∀ j, |x j| ≤ 1) → |x i| ≤ r → ∀ k ≤ 2,
      (m:ℝ)^p*‖iteratedFDeriv ℝ k
        (fun y => eval y (chartLift m (chartTrunc U V m))) x‖ < ε := by
  obtain ⟨B,hB,hBmass⟩ := chartTrunc_coeffMass U V
  have hBpos := zero_lt_one.trans hB
  let A := U.totalDegree
  let D := V.totalDegree
  let C₀ : ℝ := 64*2^6
  let rate (m : ℕ) := (m:ℝ)^(p+6)*B^(m.sqrt+1)*r^(m-(A+D*m.sqrt)-2)
  have hlim : Tendsto (fun m => C₀*rate m) atTop (𝓝 0) := by
    simpa [rate] using (tendsto_off_box_rate hBpos hr0 hr1 A D (p+6)).const_mul C₀
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((max (A+1) (D+2))^2),
    Metric.tendsto_nhds.mp hlim ε hε] with m hm hm' hs x hx hi k hk
  have hm₁ : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hM : (m:ℝ)+1 ≤ 2*(m:ℝ) := by linarith
  let P := chartTrunc U V m
  have hd : P.totalDegree ≤ m := (chartTrunc_degree_lt U V hm').le
  have hP : P.totalDegree ≤ A+D*m.sqrt := by
    simpa only [Nat.mul_comm D m.sqrt] using chartTrunc_degree U V m
  have hrpow : r^(m-P.totalDegree-2) ≤ r^(m-(A+D*m.sqrt)-2) :=
    pow_le_pow_of_le_one hr0.le hr1.le (Nat.sub_le_sub_right (Nat.sub_le_sub_left hP _) _)
  calc
    _ ≤ (m:ℝ)^p*(64*((m:ℝ)+1)^6*coeffMass P*r^(m-P.totalDegree-2)) :=
      mul_le_mul_of_nonneg_left (chartLift_small_coord_c2 P hd hr0.le hr1.le hx hi hk) (by positivity)
    _ ≤ (m:ℝ)^p*(64*(2*(m:ℝ))^6*B^(m.sqrt+1)*r^(m-(A+D*m.sqrt)-2)) := by
      have hmass0 := coeffMass_nonneg P
      have hmass := hBmass m
      change coeffMass P ≤ B^(m.sqrt+1) at hmass
      gcongr
    _ = C₀*rate m := by simp only [C₀,rate,pow_add,mul_pow]; ring
    _ < ε := (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hs)

#print axioms chartLift_small_coord_c2
#print axioms chartLift_trunc_small_uniform_c2

end Qi.RealConstruction
