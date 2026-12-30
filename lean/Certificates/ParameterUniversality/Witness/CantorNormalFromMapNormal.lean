import Witness.NormalBranchTransport

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology Polynomial
noncomputable section

/-- A local functional is supported in a specified closed set
exactly when it kills smooth fields that vanish near that set. -/
theorem normalTestSupport_subset_iff_vanishes_near_closed
    (ell : (ℝ → ℝ) →ₗ[ℝ] ℝ) {lo hi : ℝ} (hI : lo ≤ hi)
    (hLocal : ∀ f g : ℝ → ℝ, EqOn f g (Icc lo hi) → ell f = ell g)
    {K : Set ℝ} (hK : IsClosed K) :
    normalTestSupport ell ⊆ K ↔
      ∀ (f : ℝ → ℝ) (O : Set ℝ), ContDiff ℝ shapeSmoothOrder f → IsOpen O → K ⊆ O →
        EqOn f 0 O → ell f=0 := by
  constructor
  · intro hSub f O hf hO hKO hEq
    exact (normal_eq_of_eq_near_testSupport ell hI hLocal hO (hSub.trans hKO)
      hf contDiff_const hEq).trans (map_zero ell)
  · intro hOff x hx
    by_contra hxK
    obtain ⟨t,ht,_,htS,hDetect⟩ := hx Kᶜ hK.isOpen_compl hxK
    let O := (tsupport t)ᶜ
    have hKO : K ⊆ O := fun y hy hy' => (htS hy') hy
    have hEq : EqOn t 0 O := fun y hy => notMem_support.mp fun hh => hy (subset_tsupport t hh)
    exact hDetect (hOff t O ht (isClosed_tsupport t).isOpen_compl hKO hEq)

/-- The old derivative times an odd field is even. Thus a
smooth representative of the right-branch push satisfies the
actual conjugacy identity at both preimages, including at the
turning point. -/
theorem TangencyRightBranch.push_eqOn_old_interval
    {F ψ W U : ℝ → ℝ} {a : ℝ} (R : TangencyRightBranch F ψ a)
    (C : SquarePushforwardChart F ψ W U (-a) 1)
    {v b : ℝ → ℝ} (hv : IsOddField v)
    (hb : EqOn b (pushOddField F ψ v) (Icc (-a) 1)) :
    EqOn (b ∘ F) (fun x => deriv F x * v x) (Icc (-1) 1) := by
  intro x hx
  have hFRange := C.old_mapsTo hx
  have hInv := R.inverse_data _ hFRange
  have hAbs : |x| ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _,abs_le.mpr hx⟩
  have hEvenAbs : F |x| = F x := by
    by_cases hp : 0 ≤ x
    · rw [abs_of_nonneg hp]
    · rw [abs_of_neg (lt_of_not_ge hp),C.evenF x]
  have hψ : ψ (F x)=|x| := R.decreasing.injOn hInv.1 hAbs (hInv.2.trans hEvenAbs.symm)
  change b (F x) = deriv F x * v x
  rw [hb hFRange,pushOddField_apply,hψ]
  by_cases hp : 0 ≤ x
  · rw [abs_of_nonneg hp]
  · rw [abs_of_neg (lt_of_not_ge hp),even_derivative_odd C.evenF x,hv x,neg_mul_neg]

/-- The dynamical information used in the normal support
argument, separate from the analytical construction of the maps. -/
structure FeigenbaumCantorOrbitData (F : ℝ → ℝ) (a : ℝ) (K : Set ℝ) where
  closed : IsClosed K
  within : K ⊆ Icc (-a) 1
  zero_mem : (0:ℝ) ∈ K
  one_mem : (1:ℝ) ∈ K
  scaled : MapsTo (fun x => -a*x) K K
  orbit : K ≃ K
  agrees : ∀ x : K, (orbit x : ℝ) = F x
  separate_reflection : ∀ x ∈ K, -x ∈ K → x=0
  tip_aperiodic : ∀ n>0, ((⇑orbit)^[n]) (⟨0,zero_mem⟩ : K) ≠ ⟨0,zero_mem⟩
  dense_forward : ∀ x : K, DenseRange (fun n : ℕ => ((⇑orbit)^[n]) x)
  dense_backward : ∀ x : K, DenseRange (fun n : ℕ => ((⇑orbit.symm)^[n]) x)

/-- The claimed geometric properties of the smooth map
normal. The two vanishing conditions are precisely locality
near the invariant set and annihilation of infinitesimal odd
conjugacies; no support or postcomposition transfer is assumed. -/
structure FeigenbaumMapNormalData (F : ℝ → ℝ) (K : Set ℝ)
    (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) (r : ℕ) where
  bounded : ∃ B ≥ 0, JetBoundedNormal L r (Icc (-1) 1) B
  detects_even : ∃ f : ℝ → ℝ, ContDiff ℝ shapeSmoothOrder f ∧ Function.Even f ∧ L f≠0
  interval_local : ∀ f g : ℝ → ℝ, EqOn f g (Icc (-1) 1) → L f = L g
  vanishes_off_cantor : ∀ (k : ℝ → ℝ) (O : Set ℝ), ContDiff ℝ shapeSmoothOrder k →
    IsOpen O → K ⊆ O → EqOn k 0 O → L (k ∘ F)=0
  kills_odd_conjugacy : ∀ v : ℝ → ℝ, ContDiff ℝ shapeSmoothOrder v → IsOddField v →
    L (fun x => v (F x) - deriv F x * v x)=0

/-- The postcomposition normal of the map normal annihilates
the difference of an odd field and its exact branch push. -/
theorem FeigenbaumMapNormalData.pairing_of_push
    {F ψ W U : ℝ → ℝ} {a : ℝ} {K : Set ℝ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ} {r : ℕ}
    (N : FeigenbaumMapNormalData F K L r)
    (R : TangencyRightBranch F ψ a) (C : SquarePushforwardChart F ψ W U (-a) 1)
    {v b : ℝ → ℝ} (hv : ContDiff ℝ shapeSmoothOrder v) (ho : IsOddField v)
    (hPush : EqOn b (pushOddField F ψ v) (Icc (-a) 1)) :
    postcompositionNormal F L v = postcompositionNormal F L b := by
  apply sub_eq_zero.mp
  rw [←map_sub]
  change L ((v-b) ∘ F)=0
  rw [N.interval_local _ (fun x => v (F x)-deriv F x*v x) ?_]
  · exact N.kills_odd_conjugacy v hv ho
  · intro x hx
    change v (F x)-b (F x)=v (F x)-deriv F x*v x
    have he : b (F x)=deriv F x*v x := R.push_eqOn_old_interval C ho hPush hx
    rw [he]

/-- Identify the full support using a nonzero detector, regular
pull and push of local tests, and the dense half orbits. -/
theorem FeigenbaumMapNormalData.postcompositionNormal_cantor_data
    {F ψ W U : ℝ → ℝ} {a : ℝ} {K : Set ℝ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ} {r : ℕ}
    (N : FeigenbaumMapNormalData F K L r) (D : FeigenbaumCantorOrbitData F a K)
    (R : TangencyRightBranch F ψ a) (C : SquarePushforwardChart F ψ W U (-a) 1) :
    let ell := postcompositionNormal F L
    (∀ f g : ℝ → ℝ, EqOn f g (Icc (-a) 1) → ell f = ell g) ∧
      normalTestSupport ell = K ∧ (∃ B ≥ 0, JetBoundedNormal ell r (Icc (-a) 1) B) := by
  let ell := postcompositionNormal F L
  obtain ⟨B,hB,hLB⟩ := N.bounded
  obtain ⟨f,hf,hfe,hfL⟩ := N.detects_even
  obtain ⟨hLoc,hNe,_,hBound⟩ :=
    C.postcompositionNormal_data L hB hLB N.interval_local hf hfe hfL
  have hSub : normalTestSupport ell ⊆ K :=
    (normalTestSupport_subset_iff_vanishes_near_closed ell C.ordered.le hLoc D.closed).mpr
      N.vanishes_off_cantor
  refine ⟨hLoc,?_,hBound⟩
  refine normalTestSupport_eq_of_cantor_transport ell D.orbit ⟨0,D.zero_mem⟩ hSub hNe
    D.tip_aperiodic D.dense_forward D.dense_backward (fun x hx => ?_)
  have hx0 : (x:ℝ) ≠ 0 := fun hh => hx (Subtype.ext hh)
  have hReflect : -(x:ℝ) ∉ normalTestSupport ell := fun hh =>
    hx0 (D.separate_reflection x x.property (hSub hh))
  have hXi := D.within x.property
  have hOld : (x:ℝ) ∈ Icc (-1) 1 := ⟨by linarith only [hXi.1,R.scale_lt_one],hXi.2⟩
  rw [D.agrees x]
  have hT (v b : ℝ→ℝ) (hv : ContDiff ℝ shapeSmoothOrder v) (ho : IsOddField v)
      (_ : ContDiff ℝ shapeSmoothOrder b) (hP : EqOn b (pushOddField F ψ v) (Icc (-a) 1)) :
      ell v = ell b := N.pairing_of_push R C hv ho hP
  exact ⟨fun h => R.normalTestSupport_forward_regular C ell hLoc hT h hx0 hReflect,
    fun h => R.normalTestSupport_backward_regular C ell hLoc hT hOld hx0 hReflect h⟩

/-- Assemble the local signed analytic direction from an even
analytic branch, the specified Cantor dynamics, and a smooth
map normal with the two geometric annihilation properties. -/
theorem exists_signed_analytic_tangency_of_map_normal
    {F : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hF : ContDiff ℝ shapeSmoothOrder F) (hFA : AnalyticOnNhd ℝ F (Icc 0 1))
    (hEven : Function.Even F) (hF0 : F 0 = 1) (hF1 : F 1 = -a) (hFa : a < F a)
    (hMax : deriv (deriv F) 0 < 0) (hDown : ∀ x ∈ Ioc 0 1, deriv F x < 0)
    {K : Set ℝ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ} {r : ℕ}
    (N : FeigenbaumMapNormalData F K L r) (D : FeigenbaumCantorOrbitData F a K)
    {d : ℝ} (hd : d≠0) :
    let ell := postcompositionNormal F L
    normalTestSupport ell = K ∧
      ∃ W ψ U : ℝ → ℝ, SquarePushforwardChart F ψ W U (-a) 1 ∧ TangencyRightBranch F ψ a ∧
        ∃ (p : ℝ[X]) (b : ℝ→ℝ), PositiveOddDirection F ψ (Icc (-a) 1) (fun x => p.eval x) b ∧
          AnalyticOnNhd ℝ b (Icc (-a) 1) ∧ ell ((fun x => p.eval x)-b)=0 ∧
          0 < d*ell (velocityBracket (fun x => p.eval x) b) := by
  let ell := postcompositionNormal F L
  obtain ⟨W,ψ,U,C,R⟩ := square_chart_from_analytic_branch ha ha₁ hF hFA hEven hF0 hF1 hMax hDown
  obtain ⟨hLoc,hSupp,B,hB,hBound⟩ := N.postcompositionNormal_cantor_data D R C
  have hDyn : MapsTo F K K := fun x hx => D.agrees ⟨x,hx⟩ ▸ (D.orbit ⟨x,hx⟩).property
  have hPair (v b : ℝ→ℝ) (hP : PositiveOddDirection F ψ (Icc (-a) 1) v b) :
      ell v = ell b := N.pairing_of_push R C hP.smooth_v hP.odd_v hP.push
  exact ⟨hSupp,W,ψ,U,C,R,R.exists_signed_analytic_tangency C hFa D.one_mem D.scaled hDyn
    ell hSupp.symm.subset hLoc hPair r hB hBound hd⟩

#print axioms normalTestSupport_subset_iff_vanishes_near_closed
#print axioms TangencyRightBranch.push_eqOn_old_interval
#print axioms FeigenbaumMapNormalData.pairing_of_push
#print axioms FeigenbaumMapNormalData.postcompositionNormal_cantor_data
#print axioms exists_signed_analytic_tangency_of_map_normal

end
end FeigenbaumTangency
