import Witness.QuadraticTimeJets

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology Polynomial
noncomputable section

/-- The actual positive-velocity family, conjugated by the
explicit odd quadratic coordinate on its inverse branch. -/
def oddQuadraticConjugate (F v : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  oddQuadraticInverse v t (Φ t (F (oddQuadraticCoordinate v t x)))

/-- An even analytic branch on the positive side has analytic
germs on the full symmetric old interval. -/
theorem even_branch_analyticOn_old {F : ℝ → ℝ}
    (hEven : Function.Even F) (hF : AnalyticOnNhd ℝ F (Icc 0 1)) :
    AnalyticOnNhd ℝ F (Icc (-1) 1) := by
  intro x hx
  by_cases hp : 0 ≤ x
  · exact hF x ⟨hp,hx.2⟩
  · have hNeg : -x ∈ Icc (0:ℝ) 1 := ⟨by linarith only [hp],by linarith only [hx.1]⟩
    have ha : AnalyticAt ℝ (fun y => F (-y)) x := (hF _ hNeg).comp' analyticAt_id.neg
    exact ha.congr (Filter.Eventually.of_forall hEven)

/-- The analytic chart, exact conjugacy, and second-order
time jet are all properties of the same family on a common
time window about the old compact interval. -/
structure AnalyticQuadraticConjugateData
    (F v b : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) : Prop where
  even : ∀ t, Function.Even (oddQuadraticConjugate F v Φ t)
  open_chart : ∃ O : Set (ℝ×ℝ), IsOpen O ∧ ({0}:Set ℝ) ×ˢ Icc (-1) 1 ⊆ O ∧
    AnalyticOnNhd ℝ (fun z : ℝ×ℝ => oddQuadraticConjugate F v Φ z.1 z.2) O ∧
    ∀ z∈O, oddQuadraticCoordinate v z.1 (oddQuadraticConjugate F v Φ z.1 z.2) =
      Φ z.1 (F (oddQuadraticCoordinate v z.1 z.2))
  window : ∃ η > 0,
    AnalyticOnNhd ℝ (fun z : ℝ×ℝ => oddQuadraticConjugate F v Φ z.1 z.2)
      ((Ioo (-η) η) ×ˢ Icc (-1) 1) ∧
    ∀ t∈Ioo (-η) η, ∀ x∈Icc (-1) 1,
      oddQuadraticCoordinate v t (oddQuadraticConjugate F v Φ t x) =
        Φ t (F (oddQuadraticCoordinate v t x))
  jet : ∀ x∈Icc (-1) 1,
    AnalyticScalarTwoJet (fun t => oddQuadraticConjugate F v Φ t x) 0
      (F x) 0 (velocityBracket v b (F x))

/-- The time-coordinate conjugate is jointly analytic and has
the genuine quadratic bracket as its second derivative,
rather than merely a formal composition of coefficients. -/
theorem TangencyRightBranch.analyticQuadraticConjugate
    {F ψ W U v b P : ℝ → ℝ} {a : ℝ} {Φ : ℝ → ℝ → ℝ}
    (R : TangencyRightBranch F ψ a) (C : SquarePushforwardChart F ψ W U (-a) 1)
    (D : PositiveOddDirection F ψ (Icc (-a) 1) v b)
    (H : PositiveVelocityFlow (v-b) (-a) 1 P Φ)
    (hFA : AnalyticOnNhd ℝ F (Icc 0 1)) (hVA : AnalyticOnNhd ℝ v (Icc (-1) 1))
    (hBA : AnalyticOnNhd ℝ b (Icc (-a) 1)) :
    AnalyticQuadraticConjugateData F v b Φ := by
  let G := oddQuadraticConjugate F v Φ
  let Z := fun (z : ℝ×ℝ) => Φ z.1 (F (oddQuadraticCoordinate v z.1 z.2))
  let h := oddQuadraticCoordinate v
  have hEvenF := C.evenF
  have hFA' := even_branch_analyticOn_old hEvenF hFA
  have hEq := R.push_eqOn_old_interval C D.odd_v D.push
  have hEven (t : ℝ) : Function.Even (G t) := by
    intro x
    have hh : h t (-x)= -(h t x) := oddQuadraticCoordinate_odd D.odd_v t x
    change oddQuadraticInverse v t (Φ t (F (h t (-x)))) =
      oddQuadraticInverse v t (Φ t (F (h t x)))
    rw [hh,hEvenF]
  have hPoint (x : ℝ) (hx : x∈Icc (-1) 1) :
      AnalyticAt ℝ (fun z : ℝ×ℝ => G z.1 z.2) (0,x) ∧ G 0 x=F x ∧
        (fun z : ℝ×ℝ => h z.1 (G z.1 z.2)) =ᶠ[𝓝 (0,x)] Z := by
    have hy := C.old_mapsTo hx
    have hyOld : F x∈Icc (-1) 1 := ⟨by linarith only [hy.1,R.scale_lt_one],hy.2⟩
    have hVAy := hVA _ hyOld
    have hwA : AnalyticAt ℝ (v-b) (F x) := hVAy.sub (hBA _ hy)
    have hHA : AnalyticAt ℝ (fun z : ℝ×ℝ => h z.1 z.2) (0,x) :=
      oddQuadraticCoordinate_analyticAt (hVA x hx)
    have hInner : AnalyticAt ℝ (fun z : ℝ×ℝ => F (h z.1 z.2)) (0,x) :=
      (hFA' x hx).comp_of_eq' hHA (oddQuadraticCoordinate_zero v x)
    have hArg : AnalyticAt ℝ (fun z : ℝ×ℝ => (z.1,F (h z.1 z.2))) (0,x) :=
      analyticAt_fst.prod hInner
    have hZA : AnalyticAt ℝ Z (0,x) :=
      (H.analyticAt_time_zero hy hwA).comp_of_eq' hArg (by simp [h])
    have hZ0 : Z (0,x)=F x := by simp [Z,H.zero_time]
    obtain ⟨hInvA,hInv0,hInvEq⟩ := oddQuadraticInverse_analyticAt D.smooth_v hyOld hVAy
    have hArgInv : AnalyticAt ℝ (fun z : ℝ×ℝ => (z.1,Z z)) (0,x) :=
      analyticAt_fst.prod hZA
    have hInvArgVal : (fun z : ℝ×ℝ => (z.1,Z z)) (0,x)=(0,F x) := by simp [hZ0]
    have hGA : AnalyticAt ℝ (fun z : ℝ×ℝ => G z.1 z.2) (0,x) :=
      hInvA.comp_of_eq' hArgInv hInvArgVal
    have hG0 : G 0 x=F x := by
      change oddQuadraticInverse v 0 (Z (0,x))=F x
      rwa [hZ0]
    have hT : Tendsto (fun z : ℝ×ℝ => (z.1,Z z)) (𝓝 (0,x)) (𝓝 (0,F x)) := by
      rw [←hInvArgVal]
      exact hArgInv.continuousAt.tendsto
    exact ⟨hGA,hG0,hT.eventually hInvEq⟩
  let A := {z : ℝ×ℝ | AnalyticAt ℝ (fun u : ℝ×ℝ => G u.1 u.2) z}
    ∩ interior {z : ℝ×ℝ | h z.1 (G z.1 z.2)=Z z}
  have hA : IsOpen A := (isOpen_analyticAt ℝ _).inter isOpen_interior
  have hS : ({0}:Set ℝ) ×ˢ Icc (-1:ℝ) 1 ⊆ A := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t=0 at ht
    subst t
    obtain ⟨ha,_,he⟩ := hPoint x hx
    exact ⟨ha,mem_interior_iff_mem_nhds.mpr he⟩
  have hAA : AnalyticOnNhd ℝ (fun z : ℝ×ℝ => G z.1 z.2) A := fun _ hz => hz.1
  have hAE (z : ℝ×ℝ) (hz : z∈A) : h z.1 (G z.1 z.2)=Z z := by
    have he : z ∈ {z : ℝ×ℝ | h z.1 (G z.1 z.2)=Z z} := interior_subset hz.2
    exact he
  refine ⟨hEven,⟨A,hA,hS,hAA,hAE⟩,?_,?_⟩
  · obtain ⟨L,B,hL,_,h0,hB,hLB⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hA hS
    obtain ⟨η,hη,hηL⟩ := Metric.isOpen_iff.mp hL 0 (h0 (mem_singleton _))
    have hI : Ioo (-η) η ⊆ L := by
      intro t ht
      apply hηL
      rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    have hAll : Ioo (-η) η ×ˢ Icc (-1:ℝ) 1 ⊆ A := fun _ hz => hLB ⟨hI hz.1,hB hz.2⟩
    exact ⟨η,hη,fun _ hz => hAA _ (hAll hz),fun t ht x hx => hAE (t,x)
      (hAll (show (t,x) ∈ Ioo (-η) η ×ˢ Icc (-1:ℝ) 1 from ⟨ht,hx⟩))⟩
  · intro x hx
    obtain ⟨hGA,hG0,hEqG⟩ := hPoint x hx
    have hy := C.old_mapsTo hx
    have hyOld : F x∈Icc (-1) 1 := ⟨by linarith only [hy.1,R.scale_lt_one],hy.2⟩
    have hVy := hVA _ hyOld
    have hwA : AnalyticAt ℝ (v-b) (F x) := hVy.sub (hBA _ hy)
    let g := fun t => G t x
    have hPar : AnalyticAt ℝ (fun t : ℝ => (t,x)) (0:ℝ) := analyticAt_id.prod analyticAt_const
    have hgA : AnalyticAt ℝ g 0 := hGA.comp_of_eq' hPar rfl
    have hg : AnalyticScalarTwoJet g 0 (F x) (deriv g 0) (deriv (deriv g) 0) :=
      ⟨hgA,hG0,rfl,rfl⟩
    have hL := hg.oddQuadraticCoordinate hVy
    have hU := old_map_after_odd_coordinate_jet R.smoothF D.smooth_v D.smooth_b hEq
      hx (hFA' _ hx) (hVA _ hx)
    have hR := H.jet_of_moving_initial_point hU hy hwA
    have hSlide : Tendsto (fun t : ℝ => (t,x)) (𝓝 0) (𝓝 (0,x)) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto
    have hTrans : (fun t => Z (t,x)) =ᶠ[𝓝 (0:ℝ)] (fun t => h t (g t)) := by
      filter_upwards [hSlide.eventually hEqG] with t ht
      exact Eq.symm ht
    have hR' := hR.congr hTrans
    obtain ⟨_,h1,h2⟩ := hL.coefficients_eq hR'
    have hDz : deriv g 0=0 := by
      change deriv g 0+v (F x)=b (F x)+(v (F x)-b (F x)) at h1
      linarith only [h1]
    have hD2 : deriv (deriv g) 0 = velocityBracket v b (F x) := by
      have hv := (hVA _ hyOld).differentiableAt
      have hb := (hBA _ hy).differentiableAt
      rw [hDz,deriv_sub hv hb] at h2
      simp only [Pi.sub_apply,mul_zero,add_zero] at h2
      unfold velocityBracket
      linear_combination h2
    exact ⟨hgA,hG0,hDz,hD2⟩

/-- Exact critical return equations are unchanged by the
odd conjugacy whenever the finite orbit lies in the retained
old interval. The estimate is uniform in the nonnegative
iterate index; confinement is the only orbit input. -/
theorem AnalyticQuadraticConjugateData.critical_return_iff
    {F v b : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (D : AnalyticQuadraticConjugateData F v b Φ)
    (hv : ContDiff ℝ shapeSmoothOrder v) (ho : IsOddField v) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ n : ℕ,
      (∀ j ≤ n, ((oddQuadraticConjugate F v Φ t)^[j]) 0 ∈ Icc (-1:ℝ) 1) →
      (((oddQuadraticConjugate F v Φ t)^[n]) 0 = 0 ↔ ((Φ t ∘ F)^[n]) 0=0) := by
  obtain ⟨η,hη,_,hRel⟩ := D.window
  have hNear : Ioo (-η) η ∈ 𝓝 (0:ℝ) :=
    isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hη,hη⟩
  filter_upwards [hNear,oddQuadraticCoordinate_eventually_strictMonoOn hv] with t ht hMon
  intro n hStay
  let h := oddQuadraticCoordinate v t
  let g := oddQuadraticConjugate F v Φ t
  let m := Φ t ∘ F
  have h0 : h 0=0 := by
    have hh := oddQuadraticCoordinate_odd ho t 0
    have hh' : h 0 = -(h 0) := by simpa only [neg_zero] using hh
    linarith only [hh']
  have hJ (j : ℕ) (hj : j ≤ n) : h ((g^[j]) 0)=(m^[j]) 0 := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      have hr : h (g ((g^[j]) 0))=m (h ((g^[j]) 0)) :=
        hRel t ht _ (hStay j (Nat.le_trans (Nat.le_succ j) hj))
      rw [hr,ih (Nat.le_trans (Nat.le_succ j) hj)]
  have hEq := hJ n le_rfl
  constructor
  · intro hz
    rw [hz,h0] at hEq
    exact hEq.symm
  · intro hz
    apply hMon.injOn
    · have hx := hStay n le_rfl
      exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    · norm_num
    · change h ((g^[n]) 0) = h 0
      rw [hEq,hz,h0]

/-- The bounded map normal samples the actual second time
derivative of the same family at the signed bracket value. -/
theorem AnalyticQuadraticConjugateData.normal_second_derivative
    {F v b : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (D : AnalyticQuadraticConjugateData F v b Φ)
    (L : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    (hLoc : ∀ f g : ℝ → ℝ, EqOn f g (Icc (-1) 1) → L f=L g) :
    L (fun x => deriv (deriv (fun t => oddQuadraticConjugate F v Φ t x)) 0) =
      postcompositionNormal F L (velocityBracket v b) :=
  hLoc _ _ (fun x hx => (D.jet x hx).second)

/-- A signed analytic polynomial direction and actual
positive time map give an analytic conjugate family with
the same prescribed sign of its second derivative. -/
theorem TangencyRightBranch.exists_analytic_family_of_signed_direction
    {F ψ W U v b : ℝ → ℝ} {a : ℝ}
    (R : TangencyRightBranch F ψ a) (C : SquarePushforwardChart F ψ W U (-a) 1)
    (D : PositiveOddDirection F ψ (Icc (-a) 1) v b)
    (hFA : AnalyticOnNhd ℝ F (Icc 0 1)) (hVA : AnalyticOnNhd ℝ v (Icc (-1) 1))
    (hBA : AnalyticOnNhd ℝ b (Icc (-a) 1))
    (L : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    (hLoc : ∀ f g : ℝ → ℝ, EqOn f g (Icc (-1) 1) → L f=L g)
    {d : ℝ} (hSign : 0 < d*postcompositionNormal F L (velocityBracket v b)) :
    ∃ P Φ, PositiveVelocityFlow (v-b) (-a) 1 P Φ ∧ AnalyticQuadraticConjugateData F v b Φ ∧
      0 < d*L (fun x => deriv (deriv (fun t => oddQuadraticConjugate F v Φ t x)) 0) := by
  obtain ⟨P,Φ,H⟩ := D.exists_velocity_flow C.ordered.le
  have hData := R.analyticQuadraticConjugate C D H hFA hVA hBA
  exact ⟨P,Φ,H,hData,(hData.normal_second_derivative L hLoc).symm ▸ hSign⟩

/-- From the same branch, Cantor dynamics and map normal
data, construct a signed polynomial direction, the exact time
map, and a jointly analytic even family with the prescribed
nonzero second-order normal pairing. -/
theorem exists_analytic_quadratic_family_of_map_normal
    {F : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hF : ContDiff ℝ shapeSmoothOrder F) (hFA : AnalyticOnNhd ℝ F (Icc 0 1))
    (hEven : Function.Even F) (hF0 : F 0 = 1) (hF1 : F 1 = -a) (hFa : a < F a)
    (hMax : deriv (deriv F) 0 < 0) (hDown : ∀ x ∈ Ioc 0 1, deriv F x < 0)
    {K : Set ℝ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ} {r : ℕ}
    (N : FeigenbaumMapNormalData F K L r) (D : FeigenbaumCantorOrbitData F a K)
    {d : ℝ} (hd : d≠0) :
    ∃ W ψ U : ℝ → ℝ, SquarePushforwardChart F ψ W U (-a) 1 ∧ TangencyRightBranch F ψ a ∧
      ∃ (p : ℝ[X]) (b P : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ),
        let v := fun x => p.eval x
        PositiveOddDirection F ψ (Icc (-a) 1) v b ∧ AnalyticOnNhd ℝ b (Icc (-a) 1) ∧
        PositiveVelocityFlow (v-b) (-a) 1 P Φ ∧ AnalyticQuadraticConjugateData F v b Φ ∧
        0 < d*L (fun x => deriv (deriv (fun t => oddQuadraticConjugate F v Φ t x)) 0) := by
  obtain ⟨_,W,ψ,U,C,R,p,b,hDir,hBA,_,hSign⟩ :=
    exists_signed_analytic_tangency_of_map_normal ha ha₁ hF hFA hEven hF0 hF1 hFa hMax hDown N D hd
  have hVA : AnalyticOnNhd ℝ (fun x => p.eval x) (Icc (-1) 1) :=
    (AnalyticOnNhd.eval_polynomial (𝕜:=ℝ) p).mono (subset_univ _)
  obtain ⟨P,Φ,H,hData,hs⟩ := R.exists_analytic_family_of_signed_direction
    C hDir hFA hVA hBA L N.interval_local hSign
  exact ⟨W,ψ,U,C,R,p,b,P,Φ,hDir,hBA,H,hData,hs⟩

#print axioms even_branch_analyticOn_old
#print axioms TangencyRightBranch.analyticQuadraticConjugate
#print axioms AnalyticQuadraticConjugateData.critical_return_iff
#print axioms AnalyticQuadraticConjugateData.normal_second_derivative
#print axioms TangencyRightBranch.exists_analytic_family_of_signed_direction
#print axioms exists_analytic_quadratic_family_of_map_normal

end
end FeigenbaumTangency
