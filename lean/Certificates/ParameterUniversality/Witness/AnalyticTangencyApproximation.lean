import Witness.SquarePushforward
import Witness.FeigenbaumSmoothTangencyDirection

namespace FeigenbaumTangency

open Set Filter Function Polynomial
open scoped Topology Polynomial
noncomputable section

def FiniteJetBound (n : ℕ) (f : ℝ→ℝ) (I : Set ℝ) (E : ℝ) : Prop :=
  ∀ i ≤ n, ∀ x ∈ I, |iteratedDeriv i f x| ≤ E

private theorem smooth_nat_order {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) (n : ℕ) :
    ContDiff ℝ n f :=
  hf.of_le (show ((n:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)

theorem FiniteJetBound.sub {n : ℕ} {f g : ℝ→ℝ} {I : Set ℝ} {A B : ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (hA : FiniteJetBound n f I A) (hB : FiniteJetBound n g I B) :
    FiniteJetBound n (f-g) I (A+B) := by
  intro j hj x hx
  rw [iteratedDeriv_sub (smooth_nat_order hf j).contDiffAt (smooth_nat_order hg j).contDiffAt]
  exact (abs_sub _ _).trans (add_le_add (hA j hj x hx) (hB j hj x hx))

theorem FiniteJetBound.of_sub_left {n : ℕ} {f g : ℝ→ℝ} {I : Set ℝ} {A B : ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (hA : FiniteJetBound n (f-g) I A) (hB : FiniteJetBound n g I B) :
    FiniteJetBound n f I (A+B) := by
  intro j hj x hx
  have h₁ := hA j hj x hx
  rw [iteratedDeriv_sub (smooth_nat_order hf j).contDiffAt (smooth_nat_order hg j).contDiffAt] at h₁
  have h₂ := hB j hj x hx
  have he : iteratedDeriv j f x = (iteratedDeriv j f x-iteratedDeriv j g x)+iteratedDeriv j g x := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem FiniteJetBound.derivative {n : ℕ} {f : ℝ→ℝ} {I : Set ℝ} {A : ℝ}
    (h : FiniteJetBound (n+1) f I A) : FiniteJetBound n (deriv f) I A := by
  intro i hi x hx
  rw [←iteratedDeriv_succ']
  exact h (i+1) (Nat.succ_le_succ hi) x hx

theorem FiniteJetBound.mul {n : ℕ} {f g : ℝ→ℝ} {I : Set ℝ} {A B : ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : FiniteJetBound n f I A) (hB : FiniteJetBound n g I B) :
    FiniteJetBound n (fun x => f x*g x) I ((2:ℝ)^n*A*B) := by
  intro i hi x hx
  have hi' : (i:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  have h := norm_iteratedFDeriv_mul_le hf hg x hi'
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*A*B := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hA j (hj'.trans hi) x hx) (by positivity))
        (hB (i-j) ((Nat.sub_le i j).trans hi) x hx) (abs_nonneg _) (by positivity)
    _ = (2:ℝ)^i*A*B := by
      rw [←Finset.sum_mul,←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_right_mono₀ (by norm_num) hi) hA0) hB0

theorem velocityBracket_smooth {f g : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f)
    (hg : ContDiff ℝ shapeSmoothOrder g) :
    ContDiff ℝ shapeSmoothOrder (velocityBracket f g) :=
  ((contDiff_infty_iff_deriv.mp hf).2.mul hg).sub ((contDiff_infty_iff_deriv.mp hg).2.mul hf)

theorem velocityBracket_jet_bound {n : ℕ} {f g : ℝ→ℝ} {I : Set ℝ} {A B : ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : FiniteJetBound (n+1) f I A) (hB : FiniteJetBound (n+1) g I B) :
    FiniteJetBound n (velocityBracket f g) I (2*(2:ℝ)^n*A*B) := by
  have hDf := (contDiff_infty_iff_deriv.mp hf).2
  have hDg := (contDiff_infty_iff_deriv.mp hg).2
  have hA' : FiniteJetBound n f I A := fun i hi => hA i (hi.trans (Nat.le_succ n))
  have hB' : FiniteJetBound n g I B := fun i hi => hB i (hi.trans (Nat.le_succ n))
  have h₁ := FiniteJetBound.mul hDf hg hA0 hB0 hA.derivative hB'
  have h₂ := FiniteJetBound.mul hDg hf hB0 hA0 hB.derivative hA'
  have h := FiniteJetBound.sub (hDf.mul hg) (hDg.mul hf) h₁ h₂
  have he : (2:ℝ)^n*A*B+(2:ℝ)^n*B*A=2*(2:ℝ)^n*A*B := by ring
  rwa [←he]

private theorem bracket_difference_split {v b p q : ℝ→ℝ}
    (hv : Differentiable ℝ v) (hb : Differentiable ℝ b)
    (hp : Differentiable ℝ p) (hq : Differentiable ℝ q) :
    velocityBracket p q-velocityBracket v b =
      velocityBracket (p-v) q+velocityBracket v (q-b) := by
  funext x
  simp only [velocityBracket,Pi.add_apply,Pi.sub_apply,deriv_sub (hp x) (hv x),deriv_sub (hq x) (hb x)]
  ring

/-- The smooth normal is bounded in a fixed finite derivative
norm on the physical interval. -/
def JetBoundedNormal (ell : (ℝ→ℝ)→ₗ[ℝ] ℝ) (n : ℕ) (I : Set ℝ) (B : ℝ) : Prop :=
  ∀ f : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder f → ∀ E, 0 ≤ E →
    FiniteJetBound n f I E → |ell f| ≤ B*E

private theorem polynomial_eval_smooth' (p : ℝ[X]) :
    ContDiff ℝ shapeSmoothOrder (fun t => p.eval t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n a => simpa only [eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

set_option maxHeartbeats 2300000 in
/-- The finite-jet estimate for the regular branch push transfers
the sign and strict positivity from a smooth odd field to an
actual odd polynomial with an analytic pushed field. -/
theorem SquarePushforwardChart.polynomialize_signed_direction
    {F ψ W U : ℝ→ℝ} {lo hi : ℝ} (C : SquarePushforwardChart F ψ W U lo hi)
    (hI : Icc lo hi⊆Icc (-1:ℝ) 1)
    (ell : (ℝ→ℝ)→ₗ[ℝ] ℝ) (r : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hEll : JetBoundedNormal ell r (Icc lo hi) B)
    {v₀ b₀ : ℝ→ℝ} (hOld : PositiveOddDirection F ψ (Icc lo hi) v₀ b₀)
    {d : ℝ} (hSign : 0 < d*ell (velocityBracket v₀ b₀))
    (hTang : ∀ v b, PositiveOddDirection F ψ (Icc lo hi) v b → ell v=ell b) :
    ∃ (p : ℝ[X]) (b : ℝ→ℝ), PositiveOddDirection F ψ (Icc lo hi) (fun x => p.eval x) b ∧
      AnalyticOnNhd ℝ b (Icc lo hi) ∧ ell ((fun x => p.eval x)-b)=0 ∧
      0 < d*ell (velocityBracket (fun x => p.eval x) b) := by
  let I := Icc lo hi
  let n := r+1
  obtain ⟨M,hM,hPush⟩ := C.uniform_push_jet_bound n
  obtain ⟨A₀,hA₀,hVA⟩ := exists_finite_jet_bound hOld.smooth_v n (isCompact_Icc (a:=lo) (b:=hi))
  obtain ⟨B₀,hB₀,hVB⟩ := exists_finite_jet_bound hOld.smooth_b n (isCompact_Icc (a:=lo) (b:=hi))
  obtain ⟨x₀,hx₀,hMin⟩ := isCompact_Icc.exists_isMinOn ⟨lo,left_mem_Icc.mpr C.ordered.le⟩
    (hOld.smooth_v.continuous.sub hOld.smooth_b.continuous).continuousOn
  let k := v₀ x₀-b₀ x₀
  have hk : 0 < k := hOld.positive x₀ hx₀
  let J := 2*(2:ℝ)^r*((B₀+M)+A₀*M)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let V := max 1 (max (1+M) (|d| * B*J))
  have hV : 0 < V := zero_lt_one.trans_le (le_max_left _ _)
  let score := d*ell (velocityBracket v₀ b₀)
  let e := min 1 (min k score/(2*V))
  have he : 0 < e := lt_min zero_lt_one (div_pos (lt_min hk hSign) (by positivity))
  have he₁ : e ≤ 1 := min_le_left _ _
  have hEV : e*V ≤ min k score/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*V)).mp (show e ≤ min k score/(2*V) from min_le_right _ _)
    linarith only [hh]
  obtain ⟨p,hOdd,hApprox⟩ := odd_field_odd_polynomial_approximation (2*n) v₀ hOld.smooth_v hOld.odd_v he
  let v (x : ℝ) := p.eval x
  have hv : ContDiff ℝ shapeSmoothOrder v := polynomial_eval_smooth' p
  obtain ⟨b,hb,hAnalytic,hEq⟩ := C.polynomial_push p hOdd
  have hDiff : EqOn (b-b₀) (pushOddField F ψ (v-v₀)) I := by
    intro y hy
    rw [map_sub]
    simp only [Pi.sub_apply,hEq hy,hOld.push hy]
    rfl
  have hVOdd : IsOddField (v-v₀) := fun x => by
    change v (-x)-v₀ (-x)= -(v x-v₀ x)
    rw [show v (-x)= -v x from hOdd x,hOld.odd_v x]
    ring
  have hOldV (i : ℕ) (hi : i ≤ 2*n) (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
      |iteratedDeriv i (v-v₀) x| ≤ e := by
    rw [iteratedDeriv_sub (smooth_nat_order hv i).contDiffAt (smooth_nat_order hOld.smooth_v i).contDiffAt]
    exact (hApprox i hi x hx).le
  have hBdiff : FiniteJetBound n (b-b₀) I (M*e) :=
    hPush (hv.sub hOld.smooth_v) hVOdd (hb.sub hOld.smooth_b) hDiff he.le hOldV
  have hVdiff : FiniteJetBound n (v-v₀) I e := fun i hi x hx => hOldV i (by dsimp [n] at *; omega) x (hI hx)
  have hBb : FiniteJetBound n b I (B₀+M) := by
    have h := FiniteJetBound.of_sub_left hb hOld.smooth_b hBdiff hVB
    intro i hi x hx
    exact (h i hi x hx).trans (by linarith only [mul_le_mul_of_nonneg_left he₁ hM.le])
  have hD : PositiveOddDirection F ψ I v b := by
    refine ⟨hv,hb,hOdd,hEq,?_⟩
    intro x hx
    have hW := hMin hx
    change k ≤ v₀ x-b₀ x at hW
    have h1 := hVdiff 0 (Nat.zero_le _) x hx
    have h2 := hBdiff 0 (Nat.zero_le _) x hx
    simp only [iteratedDeriv_zero,Pi.sub_apply] at h1 h2
    have hh := (mul_le_mul_of_nonneg_left (show 1+M ≤ V from
      (le_max_left _ _).trans (le_max_right _ _)) he.le).trans
        (hEV.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
    linarith only [hW,hk,(abs_le.mp h1).1,(abs_le.mp h2).2,hh]
  have hBr : FiniteJetBound r (velocityBracket v b-velocityBracket v₀ b₀) I (J*e) := by
    have hsplit := bracket_difference_split
      (hOld.smooth_v.differentiable (by simp [shapeSmoothOrder]))
      (hOld.smooth_b.differentiable (by simp [shapeSmoothOrder]))
      (hv.differentiable (by simp [shapeSmoothOrder])) (hb.differentiable (by simp [shapeSmoothOrder]))
    rw [hsplit]
    have h1 := velocityBracket_jet_bound (hv.sub hOld.smooth_v) hb he.le (by positivity) hVdiff hBb
    have h2 := velocityBracket_jet_bound hOld.smooth_v (hb.sub hOld.smooth_b)
      (zero_le_one.trans hA₀) (mul_nonneg hM.le he.le) hVA hBdiff
    intro i hi x hx
    rw [iteratedDeriv_add]
    · exact (abs_add_le _ _).trans ((add_le_add (h1 i hi x hx) (h2 i hi x hx)).trans_eq (by dsimp only [J]; ring))
    · exact (smooth_nat_order (velocityBracket_smooth (hv.sub hOld.smooth_v) hb) i).contDiffAt
    · exact (smooth_nat_order (velocityBracket_smooth hOld.smooth_v (hb.sub hOld.smooth_b)) i).contDiffAt
  have hNormal := hEll _ ((velocityBracket_smooth hv hb).sub
    (velocityBracket_smooth hOld.smooth_v hOld.smooth_b)) (J*e) (mul_nonneg hJ he.le) hBr
  change |ell (velocityBracket v b-velocityBracket v₀ b₀)| ≤ B*(J*e) at hNormal
  rw [map_sub] at hNormal
  have hSmall : |d*(ell (velocityBracket v b)-ell (velocityBracket v₀ b₀))| ≤ score/2 := by
    rw [abs_mul]
    calc
      _ ≤ |d| *(B*(J*e)) := mul_le_mul_of_nonneg_left hNormal (abs_nonneg _)
      _ = e*(|d| * B*J) := by ring
      _ ≤ e*V := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) he.le
      _ ≤ score/2 := hEV.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  exact ⟨p,b,hD,hAnalytic,by rw [map_sub,hTang _ _ hD,sub_self],by
    have h := (abs_le.mp hSmall).1
    dsimp only [score] at h
    linarith only [h,hSign]⟩

#print axioms velocityBracket_jet_bound
#print axioms SquarePushforwardChart.polynomialize_signed_direction

end
end FeigenbaumTangency
