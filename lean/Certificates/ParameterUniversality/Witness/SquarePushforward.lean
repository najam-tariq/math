import Witness.SquareBranchJetTransfer
import Witness.OddPolynomialApproximation

namespace FeigenbaumTangency

open Set Filter Function MeasureTheory Polynomial
open scoped Topology Polynomial
noncomputable section

/-- Inversion in the squared coordinate, rather than inversion
of the critical branch in the original coordinate. All data
used by the old inverse on the physical interval are explicit. -/
structure SquarePushforwardChart (F ψ W U : ℝ→ℝ) (lo hi : ℝ) : Prop where
  ordered : lo < hi
  smoothF : ContDiff ℝ shapeSmoothOrder F
  evenF : Function.Even F
  smoothW : ContDiff ℝ shapeSmoothOrder W
  smoothU : ContDiff ℝ shapeSmoothOrder U
  analyticW : AnalyticOnNhd ℝ W (Icc 0 1)
  analyticU : AnalyticOnNhd ℝ U (Icc lo hi)
  square_formula : ∃ r>1, EqOn F (fun x => W (x^2)) (Ioo (-r) r)
  W_range : MapsTo W (Icc 0 1) (Icc lo hi)
  U_range : MapsTo U (Icc lo hi) (Icc 0 1)
  left_inverse : EqOn (U ∘ W) id (Icc 0 1)
  right_inverse : EqOn (W ∘ U) id (Icc lo hi)
  branch_formula : EqOn ψ (Real.sqrt ∘ U) (Icc lo hi)

theorem even_derivative_odd {F : ℝ→ℝ} (hEven : Function.Even F) :
    IsOddField (deriv F) := by
  intro x
  have hh := deriv_comp_neg (f:=F) (x:=x)
  rw [show (fun x : ℝ => F (-x))=F from funext hEven] at hh
  linarith only [hh]

theorem SquarePushforwardChart.deriv_old {F ψ W U : ℝ→ℝ} {lo hi : ℝ}
    (C : SquarePushforwardChart F ψ W U lo hi) {x : ℝ} (hx : x ∈ Icc 0 1) :
    deriv F x=(2*x)*deriv W (x^2) := by
  obtain ⟨r,hr,heq⟩ := C.square_formula
  have hx' : x ∈ Ioo (-r) r := ⟨(by linarith only [hr] : -r < 0).trans_le hx.1,hx.2.trans_lt hr⟩
  have hh : F =ᶠ[𝓝 x] fun y => W (y^2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx'] with y hy using heq hy
  rw [hh.deriv_eq]
  have hPow : HasDerivAt (fun x : ℝ => x^2) (2*x) x := by
    convert (hasDerivAt_id x).pow 2 using 1
    simp [id_eq]
  exact (((C.smoothW.differentiable (by simp [shapeSmoothOrder]) _).hasDerivAt.comp x hPow).deriv).trans
    (mul_comm _ _)

/-- Every odd polynomial is x times a polynomial in x². -/
theorem odd_polynomial_square_factor (p : ℝ[X]) (hOdd : IsOddField (fun x => p.eval x)) :
    ∃ Q : ℝ[X], ∀ x : ℝ, p.eval x=x*Q.eval (x^2) := by
  have h (p : ℝ[X]) :
      ∃ Q : ℝ[X], ∀ x : ℝ, (1/2)*(p.eval x-p.eval (-x))=x*Q.eval (x^2) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨P,hP⟩ := hp
      obtain ⟨Q,hQ⟩ := hq
      refine ⟨P+Q,fun x => ?_⟩
      simp only [eval_add]
      calc
        _ = (1/2)*(p.eval x-p.eval (-x))+(1/2)*(q.eval x-q.eval (-x)) := by ring
        _ = _ := by rw [hP,hQ]; ring
    | monomial n a =>
      rcases Nat.even_or_odd n with he|ho
      · refine ⟨0,fun x => ?_⟩
        rw [eval_monomial,eval_monomial,he.neg_pow,sub_self,mul_zero,eval_zero,mul_zero]
      · obtain ⟨j,rfl⟩ := ho
        refine ⟨monomial j a,fun x => ?_⟩
        have hn : Odd (2*j+1) := ⟨j,rfl⟩
        rw [eval_monomial,eval_monomial,eval_monomial,hn.neg_pow,pow_succ,pow_mul]
        ring
  obtain ⟨Q,hQ⟩ := h p
  refine ⟨Q,fun x => ?_⟩
  calc
    _ = (1/2)*(p.eval x-p.eval (-x)) := by
      have h : p.eval (-x)= -p.eval x := hOdd x
      rw [h]
      ring
    _ = _ := hQ x

private theorem polynomial_eval_smooth (Q : ℝ[X]) :
    ContDiff ℝ shapeSmoothOrder (fun x => Q.eval x) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n a => simpa only [eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

private theorem polynomial_eval_analyticAt (Q : ℝ[X]) (y : ℝ) :
    AnalyticAt ℝ (fun x => Q.eval x) y := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n a => simpa only [eval_monomial] using analyticAt_const.mul (analyticAt_id.pow n)

/-- The analytic push of an actual odd polynomial. The displayed
formula remains regular at the top endpoint U=0. -/
def polynomialSquarePush (W U : ℝ→ℝ) (Q : ℝ[X]) (y : ℝ) : ℝ :=
  (2*U y)*deriv W (U y)*Q.eval (U y)

theorem SquarePushforwardChart.polynomial_push
    {F ψ W U : ℝ→ℝ} {lo hi : ℝ} (C : SquarePushforwardChart F ψ W U lo hi)
    (p : ℝ[X]) (hOdd : IsOddField (fun x => p.eval x)) :
    ∃ b : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder b ∧ AnalyticOnNhd ℝ b (Icc lo hi) ∧
      EqOn b (pushOddField F ψ (fun x => p.eval x)) (Icc lo hi) := by
  obtain ⟨Q,hQ⟩ := odd_polynomial_square_factor p hOdd
  let b := polynomialSquarePush W U Q
  have hQC := polynomial_eval_smooth Q
  have hDA := (contDiff_infty_iff_deriv.mp C.smoothW).2
  have hSmooth : ContDiff ℝ shapeSmoothOrder b :=
    ((contDiff_const.mul C.smoothU).mul (hDA.comp C.smoothU)).mul (hQC.comp C.smoothU)
  refine ⟨b,hSmooth,?_,?_⟩
  · intro y hy
    have hU := C.analyticU y hy
    have hW := ((C.analyticW _ (C.U_range hy)).deriv).comp hU
    have hQAnalytic := polynomial_eval_analyticAt Q (U y)
    exact ((analyticAt_const.mul hU).mul hW).mul (hQAnalytic.comp hU)
  · intro y hy
    have hr : (ψ y)^2=U y := by
      have h : ψ y=Real.sqrt (U y) := C.branch_formula hy
      rw [h,Real.sq_sqrt (C.U_range hy).1]
    have hψval : ψ y=Real.sqrt (U y) := C.branch_formula hy
    have hψI : ψ y ∈ Icc 0 1 := by
      rw [hψval]
      exact ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt (C.U_range hy).2).trans_eq Real.sqrt_one⟩
    rw [pushOddField_apply,C.deriv_old hψI,hQ,hr]
    unfold b polynomialSquarePush
    rw [←hr]
    ring

/-- One maximum bounds all derivatives through a fixed order on
a compact interval. -/
theorem exists_finite_jet_bound {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f)
    (n : ℕ) {I : Set ℝ} (hI : IsCompact I) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i ≤ n, ∀ x ∈ I, |iteratedDeriv i f x| ≤ D := by
  induction n with
  | zero =>
    obtain ⟨B,hB⟩ := hI.exists_bound_of_continuousOn hf.continuous.continuousOn
    refine ⟨max 1 B,le_max_left _ _,fun i hi x hx => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi,iteratedDeriv_zero]
    exact (by simpa only [Real.norm_eq_abs] using hB x hx : |f x| ≤ B).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨D,hD,hDb⟩ := ih
    have hn : ((n+1:ℕ):WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
    obtain ⟨B,hB⟩ := hI.exists_bound_of_continuousOn
      (hf.continuous_iteratedDeriv (n+1) hn).continuousOn
    refine ⟨max D B,hD.trans (le_max_left _ _),fun i hi x hx => ?_⟩
    by_cases h : i ≤ n
    · exact (hDb i h x hx).trans (le_max_left _ _)
    · have he : i=n+1 := by omega
      rw [he]
      exact (by simpa only [Real.norm_eq_abs] using hB x hx : |iteratedDeriv (n+1) f x| ≤ B).trans
        (le_max_right _ _)

/-- The odd push loses at most twice the requested jet order,
with one constant independent of the tested odd field. No
derivative of ψ at the critical endpoint is used. -/
theorem SquarePushforwardChart.uniform_push_jet_bound
    {F ψ W U : ℝ→ℝ} {lo hi : ℝ} (C : SquarePushforwardChart F ψ W U lo hi) (n : ℕ) :
    ∃ M > 0, ∀ {v b : ℝ→ℝ},
      ContDiff ℝ shapeSmoothOrder v → IsOddField v → ContDiff ℝ shapeSmoothOrder b →
      EqOn b (pushOddField F ψ v) (Icc lo hi) →
      ∀ {E : ℝ}, 0 ≤ E →
        (∀ i ≤ 2*n, ∀ x ∈ Icc (-1:ℝ) 1, |iteratedDeriv i v x| ≤ E) →
        ∀ j ≤ n, ∀ y ∈ Icc lo hi, |iteratedDeriv j b y| ≤ M*E := by
  obtain ⟨D,hD,hDJ⟩ := exists_finite_jet_bound C.smoothU n (isCompact_Icc (a:=lo) (b:=hi))
  have hF' : ContDiff ℝ shapeSmoothOrder (deriv F) := (contDiff_infty_iff_deriv.mp C.smoothF).2
  obtain ⟨A,hA,hAJ⟩ := exists_finite_jet_bound hF' (2*n) (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  let G := (2:ℝ)^(2*n)*A
  let M := (n.factorial:ℝ)*G*D^n
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hG : 0 < G := mul_pos (by positivity) hApos
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M,hM,fun {v b} hv hOdd hb hPush {E} hE hV j hj y hy => ?_⟩
  let f (x : ℝ) := deriv F x*v x
  have hf : ContDiff ℝ shapeSmoothOrder f := hF'.mul hv
  have he : Function.Even f := by
    intro x
    change deriv F (-x)*v (-x)=_
    rw [even_derivative_odd C.evenF x,hOdd x,neg_mul_neg]
  have hRead : EqOn (b ∘ W) (f ∘ Real.sqrt) (Icc 0 1) := by
    intro x hx
    change b (W x)=_
    rw [hPush (C.W_range hx),pushOddField_apply,C.branch_formula (C.W_range hx)]
    change deriv F (Real.sqrt (U (W x)))*v (Real.sqrt (U (W x)))=_
    have hh : U (W x)=x := C.left_inverse hx
    rw [hh]
    rfl
  have hSmall (i : ℕ) (hi' : i ≤ 2*n) (x : ℝ) (hx : |x| ≤ 1) :
      |iteratedDeriv i f x| ≤ G*E := by
    have hi'' : (i:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
    have hProd := norm_iteratedFDeriv_mul_le hF' hv x hi''
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at hProd
    have hx' := abs_le.mp hx
    refine hProd.trans ?_
    calc
      _ ≤ ∑ a ∈ Finset.range (i+1), (i.choose a:ℝ)*A*E := by
        apply Finset.sum_le_sum
        intro a ha
        have ha' : a ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hAJ a (ha'.trans hi') x hx') (by positivity))
          (hV (i-a) ((Nat.sub_le i a).trans hi') x hx') (abs_nonneg _) (by positivity)
      _ = (2:ℝ)^i*A*E := by
        rw [←Finset.sum_mul,←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose, Nat.cast_pow]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_right_mono₀ (by norm_num) hi') hApos.le) hE
  have hJet := square_chart_jet_transfer C.ordered hf he hb C.smoothW C.smoothU C.U_range
    C.right_inverse hRead j (mul_nonneg hG.le hE) hD (fun i hi => hSmall i (hi.trans (by omega)))
    (fun z hz i _ hi => hDJ i (hi.trans hj) z hz) hy
  refine hJet.trans ?_
  calc
    _ = ((j.factorial:ℝ)*G*D^j)*E := by ring
    _ ≤ M*E := by
      apply mul_le_mul_of_nonneg_right _ hE
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hG.le
      · exact pow_right_mono₀ hD hj
      · positivity
      · positivity

#print axioms odd_polynomial_square_factor
#print axioms SquarePushforwardChart.polynomial_push
#print axioms exists_finite_jet_bound
#print axioms SquarePushforwardChart.uniform_push_jet_bound

end
end FeigenbaumTangency
