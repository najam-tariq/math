import Witness.LanfordSmoothExpandingLine
import Witness.OddPolynomialApproximation

namespace FeigenbaumTangency
open Set Filter Function Polynomial
open scoped Topology Polynomial
noncomputable section

def oldCoeffSmoothDirection (v : WienerCoeffs) : oldSmoothEvenDirections :=
  Classical.choose (oldCoeffDirection_exists_smooth v)

theorem oldCoeffSmoothDirection_eqOn (v : WienerCoeffs) :
    EqOn (oldCoeffSmoothDirection v).val (lanfordRealCoeffDirection v) (Icc (-1:ℝ) 1) :=
  Classical.choose_spec (oldCoeffDirection_exists_smooth v)

def oldCoeffJet (v : WienerCoeffs) : CompletedOldRealJets 4 :=
  oldRealJetDense 4 (oldCoeffSmoothDirection v)

theorem oldCoeffJet_eq_of_eqOn {v : WienerCoeffs} (h : oldSmoothEvenDirections)
    (hEq : EqOn h.val (lanfordRealCoeffDirection v) (Icc (-1:ℝ) 1)) :
    oldCoeffJet v=oldRealJetDense 4 h :=
  oldRealJetDense_eq_of_eqOn 4 _ _ ((oldCoeffSmoothDirection_eqOn v).trans hEq.symm)

private theorem realCoeffDirection_add_old (f g : WienerCoeffs) {x : ℝ}
    (hx : x∈Icc (-1:ℝ) 1) :
    lanfordRealCoeffDirection (f+g) x=lanfordRealCoeffDirection f x+lanfordRealCoeffDirection g x := by
  let L := lanfordRealCoeffDirectionCLM x (abs_le.mpr hx)
  have h (v : WienerCoeffs) : L v=lanfordRealCoeffDirection v x :=
    lanfordRealCoeffDirectionCLM_apply v (abs_le.mpr hx)
  rw [←h,←h f,←h g,map_add]

private theorem realCoeffDirection_smul_old (c : ℝ) (v : WienerCoeffs)
    {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) :
    lanfordRealCoeffDirection (c • v) x=c*lanfordRealCoeffDirection v x := by
  let L := lanfordRealCoeffDirectionCLM x (abs_le.mpr hx)
  have h (v : WienerCoeffs) : L v=lanfordRealCoeffDirection v x :=
    lanfordRealCoeffDirectionCLM_apply v (abs_le.mpr hx)
  rw [←h,←h v,map_smul,smul_eq_mul]

/-- Coefficient directions determine a linear map into the
completed real jets; the smooth representative is immaterial. -/
def oldCoeffJetLinear : WienerCoeffs →ₗ[ℝ] CompletedOldRealJets 4 where
  toFun := oldCoeffJet
  map_add' := by
    intro f g
    have he : EqOn (oldCoeffSmoothDirection f+oldCoeffSmoothDirection g).val
        (lanfordRealCoeffDirection (f+g)) (Icc (-1:ℝ) 1) := by
      intro x hx
      change (oldCoeffSmoothDirection f).val x+(oldCoeffSmoothDirection g).val x=_
      rw [oldCoeffSmoothDirection_eqOn f hx,oldCoeffSmoothDirection_eqOn g hx,
        realCoeffDirection_add_old f g hx]
    exact (oldCoeffJet_eq_of_eqOn _ he).trans (map_add (oldRealJetDense 4) _ _)
  map_smul' := by
    intro c v
    have he : EqOn (c • oldCoeffSmoothDirection v).val
        (lanfordRealCoeffDirection (c • v)) (Icc (-1:ℝ) 1) := by
      intro x hx
      change c*(oldCoeffSmoothDirection v).val x=_
      rw [oldCoeffSmoothDirection_eqOn v hx,realCoeffDirection_smul_old c v hx]
    exact (oldCoeffJet_eq_of_eqOn _ he).trans (map_smul (oldRealJetDense 4) _ _)

@[simp] theorem oldCoeffJetLinear_apply (v : WienerCoeffs) :
    oldCoeffJetLinear v=oldCoeffJet v := rfl

private theorem even_polynomial_normalized_coeff_direction (q : ℝ[X])
    (hEven : Function.Even (fun x => q.eval x)) (h0 : q.eval 0=0) :
    ∃ v : WienerCoeffs, ∀ x, lanfordRealCoeffDirection v x=q.eval x := by
  obtain ⟨P,hP⟩ := even_polynomial_square_factor q hEven
  have hP0 : P.eval 0=0 := by simpa using (hP 0).symm.trans h0
  have hc : P.coeff 0=0 := by rwa [coeff_zero_eq_eval_zero]
  obtain ⟨R,hR⟩ := X_dvd_iff.mpr hc
  let S : ℝ[X] := -(R.comp (1+Polynomial.C (5/2)*X))
  let v := lanfordWeight (wienerPolynomial S)
  refine ⟨v,fun x => ?_⟩
  change 1-x^2*wienerEval ((x^2-1)/(5/2))
    (lanfordUnweight (lanfordWeight (wienerPolynomial S)))-1=q.eval x
  rw [lanford_unweight_weight,wienerEval_polynomial,hP,hR,eval_mul,eval_X]
  have he : S.eval ((x^2-1)/(5/2))= -R.eval (x^2) := by
    simp only [S,eval_neg,eval_comp,eval_add,eval_one,eval_mul,eval_C,eval_X]
    rw [show 1+(5/2)*((x^2-1)/(5/2))=x^2 by ring]
  rw [he]
  ring

private theorem old_smooth_even_normalized_polynomial_approx (f : oldSmoothEvenDirections)
    {ε : ℝ} (hε : 0<ε) :
    ∃ q : ℝ[X], ∃ g : oldSmoothEvenDirections,
      (∀ x, g.val x=q.eval x) ∧
      FiniteJetBound 4 (g.val-f.val) (Icc (-1:ℝ) 1) (ε/2) := by
  obtain ⟨p,hpE,hpApprox⟩ := parity_field_polynomial_approximation 4 f.val f.property.1
    (Or.inl (rfl : (1:ℝ)=1)) (fun x => by rw [one_mul,f.property.2.1 x])
    (show 0<ε/4 by positivity)
  let q := p-Polynomial.C (p.eval 0)
  let g := fun x => q.eval x
  have hSmooth (P : ℝ[X]) : ContDiff ℝ shapeSmoothOrder (fun x => P.eval x) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simpa only [eval_add] using hp.add hq
    | monomial n a => simpa only [eval_monomial] using contDiff_const.mul (contDiff_id.pow n)
  have hg : ContDiff ℝ shapeSmoothOrder g := hSmooth q
  have hEv : Function.Even g := by
    intro x
    simp only [g,q,eval_sub,eval_C,hpE,one_mul]
  have hg0 : g 0=0 := by simp [g,q]
  let z : oldSmoothEvenDirections := ⟨g,hg,hEv,hg0⟩
  refine ⟨q,z,fun _ => rfl,?_⟩
  have hp0 : |p.eval 0|≤ε/4 := by
    have h := hpApprox 0 (by omega) 0 (by norm_num)
    rw [iteratedDeriv_zero,iteratedDeriv_zero,f.property.2.2,sub_zero] at h
    exact h.le
  have hFirst : FiniteJetBound 4 ((fun x => p.eval x)-f.val) (Icc (-1:ℝ) 1) (ε/4) := by
    intro j hj x hx
    have hJ : (j:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
    rw [iteratedDeriv_sub ((hSmooth p).of_le hJ).contDiffAt
      (f.property.1.of_le hJ).contDiffAt]
    exact (hpApprox j hj x hx).le
  have hc : FiniteJetBound 4 (fun _ => p.eval 0) (Icc (-1:ℝ) 1) (ε/4) := by
    intro j hj x hx
    rw [iteratedDeriv_const]
    split_ifs
    · exact hp0
    · rw [abs_zero]
      positivity
  have hB := FiniteJetBound.sub ((hSmooth p).sub f.property.1) contDiff_const hFirst hc
  have he : (z.val-f.val)=((fun x => p.eval x)-f.val)-(fun _ => p.eval 0) := by
    funext x
    change q.eval x-f.val x=p.eval x-f.val x-p.eval 0
    rw [eval_sub,eval_C]
    ring
  rw [he]
  simpa only [show ε/4+ε/4=ε/2 by ring] using hB

/-- The analytic coefficient directions are dense in the
completed normalized even real fourth-jet space. -/
theorem oldCoeffJetLinear_denseRange : DenseRange oldCoeffJetLinear := by
  intro z
  refine (oldRealJetDense_denseRange 4).induction_on
    (p:=fun x => x∈closure (Set.range oldCoeffJetLinear)) z isClosed_closure ?_
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨q,g,hg,hB⟩ := old_smooth_even_normalized_polynomial_approx f hε
  obtain ⟨v,hv⟩ := even_polynomial_normalized_coeff_direction q
    (fun x => by
      change q.eval (-x)=q.eval x
      rw [←hg,←hg]
      exact g.property.2.1 x)
    (by rw [←hg]; exact g.property.2.2)
  have he : EqOn g.val (lanfordRealCoeffDirection v) (Icc (-1:ℝ) 1) :=
    fun x _ => (hg x).trans (hv x).symm
  refine ⟨oldCoeffJetLinear v,⟨v,rfl⟩,?_⟩
  rw [oldCoeffJetLinear_apply,oldCoeffJet_eq_of_eqOn g he,dist_comm]
  change dist ((oldRealJetDense 4 g):OldRealFullJets 4) ((oldRealJetDense 4 f):OldRealFullJets 4)<ε
  rw [dist_eq_norm]
  have hB' : ‖oldRealJetDense 4 (g-f)‖≤ε/2 :=
    (oldRealFullJet_norm_iff 4 (g-f).val (g-f).property.1 (by positivity)).mpr hB
  rw [map_sub] at hB'
  exact hB'.trans_lt (by linarith only [hε])

#print axioms oldCoeffJetLinear_denseRange
end
end FeigenbaumTangency
