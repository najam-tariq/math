import Witness.LanfordActualSignedTangency
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace FeigenbaumTangency
open Set Function Filter
open scoped Topology
noncomputable section

/-- A moving input with zero first velocity contributes only the
spatial derivative multiplied by its acceleration. -/
theorem AnalyticScalarTwoJet.joint_stationary_input
    {G : ℝ×ℝ → ℝ} {Y : ℝ→ℝ} {y a b c k : ℝ}
    (hG : AnalyticAt ℝ G (0,y))
    (hY : AnalyticScalarTwoJet Y 0 y 0 k)
    (ht : AnalyticScalarTwoJet (fun t => G (t,y)) 0 a 0 b)
    (hx : HasDerivAt (fun x => G (0,x)) c y) :
    AnalyticScalarTwoJet (fun t => G (t,Y t)) 0 a 0 (b+c*k) := by
  let D := fderiv ℝ G
  let P : ℝ → ℝ×ℝ := fun t => (t,Y t)
  let Q : ℝ → ℝ×ℝ := fun t => (t,y)
  let V : ℝ → ℝ×ℝ := fun t => (1,deriv Y t)
  let U : ℝ → ℝ×ℝ := fun _ => (1,0)
  have hp : P 0=(0,y) := by simp only [P,hY.value]
  have hPa : AnalyticAt ℝ P 0 := analyticAt_id.prod hY.analytic
  have hQa : AnalyticAt ℝ Q 0 := analyticAt_id.prod analyticAt_const
  have hPd : HasDerivAt P (1,0) 0 := by
    have h := hY.analytic.differentiableAt.hasDerivAt
    rw [hY.first] at h
    exact (hasDerivAt_id (0:ℝ)).prodMk h
  have hQd : HasDerivAt Q (1,0) 0 :=
    (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 y)
  have hVd : HasDerivAt V (0,k) 0 := by
    have h := hY.analytic.deriv.differentiableAt.hasDerivAt
    rw [hY.second] at h
    exact (hasDerivAt_const 0 (1:ℝ)).prodMk h
  have hUd : HasDerivAt U (0,0) 0 := hasDerivAt_const 0 _
  have hBase : D (0,y) (0,1)=c := by
    have hh := hG.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq y
      ((hasDerivAt_const y (0:ℝ)).prodMk (hasDerivAt_id y)) rfl
    exact hh.unique hx
  have hEvP : deriv (G ∘ P) =ᶠ[𝓝 0] fun t => D (P t) (V t) := by
    have hpA : ∀ᶠ t in 𝓝 (0:ℝ), AnalyticAt ℝ G (P t) :=
      hPa.continuousAt.tendsto.eventually
        ((show AnalyticAt ℝ G (P 0) from hp.symm ▸ hG).eventually_analyticAt)
    filter_upwards [hpA,hY.analytic.eventually_analyticAt] with t ht' hy'
    exact (ht'.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk hy'.differentiableAt.hasDerivAt)).deriv
  have hEvQ : deriv (G ∘ Q) =ᶠ[𝓝 0] fun t => D (Q t) (U t) := by
    filter_upwards [hQa.continuousAt.tendsto.eventually hG.eventually_analyticAt] with t ht'
    exact (ht'.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
  have hDd := hG.fderiv.differentiableAt.hasFDerivAt
  have hDP : HasDerivAt (fun t => D (P t)) (fderiv ℝ D (0,y) (1,0)) 0 :=
    hDd.comp_hasDerivAt_of_eq 0 hPd hp.symm
  have hDQ : HasDerivAt (fun t => D (Q t)) (fderiv ℝ D (0,y) (1,0)) 0 :=
    hDd.comp_hasDerivAt_of_eq 0 hQd rfl
  have hU0 : U 0=(1,0) := rfl
  have hV0 : V 0=(1,0) := by simp only [V,hY.first]
  have hSecond : deriv (deriv (G ∘ P)) 0 =
      deriv (deriv (G ∘ Q)) 0+c*k := by
    rw [hEvP.deriv_eq,hEvQ.deriv_eq,(hDP.clm_apply hVd).deriv,(hDQ.clm_apply hUd).deriv]
    change fderiv ℝ D (0,y) (1,0) (V 0) + D (P 0) (0,k) =
      fderiv ℝ D (0,y) (1,0) (U 0) + D (Q 0) (0,0) + c*k
    rw [hp,hU0,hV0,show Q 0=((0:ℝ),y) from rfl,
      show ((0:ℝ),(0:ℝ))=(0:ℝ×ℝ) from rfl,map_zero,add_zero,
      show ((0:ℝ),k)=k • ((0:ℝ),(1:ℝ)) by simp [Prod.smul_mk],
      map_smul,hBase,smul_eq_mul,mul_comm k c]
  have hFirst : deriv (G ∘ P) 0=deriv (G ∘ Q) 0 := by
    rw [hEvP.eq_of_nhds,hEvQ.eq_of_nhds,hp,hU0,hV0]
  exact ⟨hG.comp_of_eq hPa hp, (congrArg G hp).trans ht.value,
    hFirst.trans ht.first, hSecond.trans (congrArg (· + c*k) ht.second)⟩

private theorem AnalyticScalarTwoJet.div_stationary
    {f g : ℝ→ℝ} {a b A B : ℝ}
    (hf : AnalyticScalarTwoJet f 0 a 0 A) (hg : AnalyticScalarTwoJet g 0 b 0 B)
    (hb : b≠0) :
    AnalyticScalarTwoJet (fun t => f t/g t) 0 (a/b) 0 ((A-(a/b)*B)/b) := by
  have hInv : AnalyticAt ℝ (fun x : ℝ => x⁻¹) b := analyticAt_id.inv hb
  have hD : deriv (fun x : ℝ => x⁻¹) b = -(b^2)⁻¹ := (hasDerivAt_inv hb).deriv
  have hJ := hf.mul (hg.comp (AnalyticScalarTwoJet.canonical hInv))
  rw [hD] at hJ
  convert hJ using 1
  · ring
  · field_simp; ring

private theorem old_base_slice_hasDerivAt {G : ℝ×ℝ→ℝ} {F : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F)
    (hG : ∀ x∈Icc (-1:ℝ) 1, AnalyticAt ℝ G (0,x))
    (hBase : EqOn (fun x => G (0,x)) F (Icc (-1) 1)) {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) :
    HasDerivAt (fun y => G (0,y)) (deriv F x) x := by
  have hd := ((hG x hx).comp_of_eq'
    (analyticAt_const.prod (analyticAt_id (z:=x))) rfl).differentiableAt.hasDerivAt
  have hFd := (hF.differentiable (by simp [shapeSmoothOrder]) x).hasDerivAt
  have hWithin := hFd.hasDerivWithinAt.congr_of_mem (fun y hy => hBase hy) hx
  have hu := uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1) x hx
  have h := (hd.hasDerivWithinAt.derivWithin hu).symm.trans (hWithin.derivWithin hu)
  exact h ▸ hd

private def quadraticReturnFamily (G : ℝ×ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  normalizedRealReturn (fun x => G (z.1,x)) z.2

private theorem quadraticReturnFamily_analyticAt {G : ℝ×ℝ→ℝ} {x : ℝ}
    (h1 : AnalyticAt ℝ G (0,1)) (hs : G (0,1) ≠ 0)
    (hu : AnalyticAt ℝ G (0,G (0,1)*x))
    (hv : AnalyticAt ℝ G (0,G (0,G (0,1)*x))) :
    AnalyticAt ℝ (quadraticReturnFamily G) (0,x) := by
  let s : ℝ×ℝ → ℝ := fun z => G (z.1,1)
  have ha : AnalyticAt ℝ s (0,x) :=
    h1.comp_of_eq' (analyticAt_fst.prod analyticAt_const) rfl
  let u : ℝ×ℝ → ℝ := fun z => s z*z.2
  have haU : AnalyticAt ℝ u (0,x) := ha.mul analyticAt_snd
  let v : ℝ×ℝ → ℝ := fun z => G (z.1,u z)
  have haV : AnalyticAt ℝ v (0,x) := hu.comp_of_eq' (analyticAt_fst.prod haU) rfl
  have haW : AnalyticAt ℝ (fun z : ℝ×ℝ => G (z.1,v z)) (0,x) :=
    hv.comp_of_eq' (analyticAt_fst.prod haV) rfl
  exact haW.div ha hs

private theorem quadraticReturnFamily_twoJet {G : ℝ×ℝ→ℝ} {F J : ℝ→ℝ} {x : ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hs : F 1≠0)
    (hG : ∀ y∈Icc (-1:ℝ) 1, AnalyticAt ℝ G (0,y))
    (hJ : ∀ y∈Icc (-1:ℝ) 1, AnalyticScalarTwoJet (fun t => G (t,y)) 0 (F y) 0 (J y))
    (hu : F 1*x∈Icc (-1:ℝ) 1) (hv : F (F 1*x)∈Icc (-1:ℝ) 1) :
    AnalyticScalarTwoJet (fun t => quadraticReturnFamily G (t,x)) 0
      (normalizedRealReturn F x) 0 (normalizedRealReturnTangent F J x) := by
  have hBase : EqOn (fun y => G (0,y)) F (Icc (-1) 1) := fun y hy => (hJ y hy).value
  let s : ℝ→ℝ := fun t => G (t,1)
  let U : ℝ→ℝ := fun t => s t*x
  let V : ℝ→ℝ := fun t => G (t,U t)
  have hS : AnalyticScalarTwoJet s 0 (F 1) 0 (J 1) := hJ 1 (by norm_num)
  have hU : AnalyticScalarTwoJet U 0 (F 1*x) 0 (J 1*x) := by
    simpa only [mul_zero,zero_mul,add_zero] using hS.mul (AnalyticScalarTwoJet.const 0 x)
  have hV : AnalyticScalarTwoJet V 0 (F (F 1*x)) 0
      (J (F 1*x)+deriv F (F 1*x)*(J 1*x)) :=
    AnalyticScalarTwoJet.joint_stationary_input (hG _ hu) hU (hJ _ hu)
      (old_base_slice_hasDerivAt hF hG hBase hu)
  have hW := AnalyticScalarTwoJet.joint_stationary_input (hG _ hv) hV (hJ _ hv)
    (old_base_slice_hasDerivAt hF hG hBase hv)
  convert hW.div_stationary hS hs using 1
  rw [normalizedRealReturnTangent_apply,normalizedRealReturn]
  ring

/-- The actual normalized returns propagate the second jet of a stationary
time curve by precisely the same real linear operator as first variations. -/
theorem normalizedRealReturn_iterate_quadratic_jet
    {G : ℝ×ℝ→ℝ} {F J : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hs : F 1≠0)
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1) 1))
    (hU : MapsTo (fun x => F 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hV : MapsTo (fun x => F (F 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hG : ∀ x∈Icc (-1:ℝ) 1, AnalyticAt ℝ G (0,x))
    (hJ : ∀ x∈Icc (-1:ℝ) 1, AnalyticScalarTwoJet (fun t => G (t,x)) 0 (F x) 0 (J x))
    (n : ℕ) :
    ∀ x∈Icc (-1:ℝ) 1,
      AnalyticScalarTwoJet (fun t => ((normalizedRealReturn^[n]) (fun y => G (t,y))) x)
        0 (F x) 0 (((normalizedRealReturnTangent F)^[n]) J x) := by
  let K := fun n (z : ℝ×ℝ) => ((normalizedRealReturn^[n]) (fun y => G (z.1,y))) z.2
  have hK (m : ℕ) : K (m+1)=quadraticReturnFamily (K m) := by
    funext z
    simp only [K,quadraticReturnFamily,Function.iterate_succ_apply']
  have hAll (m : ℕ) :
      (∀ y∈Icc (-1:ℝ) 1, AnalyticAt ℝ (K m) (0,y)) ∧
      ∀ y∈Icc (-1:ℝ) 1, AnalyticScalarTwoJet (fun t => K m (t,y)) 0 (F y) 0
        (((normalizedRealReturnTangent F)^[m]) J y) := by
    induction m with
    | zero => exact ⟨hG,hJ⟩
    | succ m IH =>
      obtain ⟨ha,ht⟩ := IH
      have hEq (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : K m (0,y)=F y := (ht y hy).value
      have h1 : (1:ℝ)∈Icc (-1) 1 := by norm_num
      have hs' : K m (0,1)≠0 := hEq 1 h1 ▸ hs
      rw [hK]
      refine ⟨?_,?_⟩
      · intro y hy
        apply quadraticReturnFamily_analyticAt (ha 1 h1) hs'
        · rw [hEq 1 h1]
          exact ha _ (hU hy)
        · rw [hEq 1 h1,hEq _ (hU hy)]
          exact ha _ (hV hy)
      · intro y hy
        rw [Function.iterate_succ_apply',←hFix hy]
        exact quadraticReturnFamily_twoJet hF hs ha ht (hU hy) (hV hy)
  exact (hAll n).2

/-- Critical-value normalization of the local analytic time family. -/
def criticalNormalizedFamily (G : ℝ×ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  normalizeCriticalValue (fun x => G (z.1,x)) z.2

theorem criticalNormalizedFamily_analytic_jet
    {G : ℝ×ℝ→ℝ} {F J : ℝ→ℝ} (hF : ContDiff ℝ shapeSmoothOrder F) (h0 : F 0=1)
    (hG : ∀ y∈Icc (-1:ℝ) 1, AnalyticAt ℝ G (0,y))
    (hJ : ∀ y∈Icc (-1:ℝ) 1, AnalyticScalarTwoJet (fun t => G (t,y)) 0 (F y) 0 (J y))
    {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) :
    AnalyticAt ℝ (criticalNormalizedFamily G) (0,x) ∧
      AnalyticScalarTwoJet (fun t => criticalNormalizedFamily G (t,x)) 0 (F x) 0
        (normalizedMapTangent F J x) := by
  have hBase : EqOn (fun y => G (0,y)) F (Icc (-1) 1) := fun y hy => (hJ y hy).value
  have hd : G (0,0)=1 := (hJ 0 (by norm_num)).value.trans h0
  let s : ℝ×ℝ→ℝ := fun z => G (z.1,0)
  have ha : AnalyticAt ℝ s (0,x) :=
    (hG 0 (by norm_num)).comp_of_eq' (analyticAt_fst.prod analyticAt_const) rfl
  let U : ℝ×ℝ→ℝ×ℝ := fun z => (z.1,s z*z.2)
  have hU : AnalyticAt ℝ U (0,x) := analyticAt_fst.prod (ha.mul analyticAt_snd)
  have hU0 : U (0,x)=(0,x) := by simp [U,s,hd]
  have hA : AnalyticAt ℝ (criticalNormalizedFamily G) (0,x) :=
    ((hG x hx).comp_of_eq' hU hU0).div ha (by change G (0,0)≠0; rw [hd]; norm_num)
  refine ⟨hA,?_⟩
  have hS : AnalyticScalarTwoJet (fun t => s (t,x)) 0 1 0 (J 0) := by
    simpa only [h0] using hJ 0 (by norm_num)
  have hJ₁ : AnalyticScalarTwoJet (fun t => s (t,x)*x) 0 x 0 (J 0*x) := by
    simpa only [one_mul,mul_zero,zero_mul,add_zero] using
      hS.mul (AnalyticScalarTwoJet.const 0 x)
  have hC := AnalyticScalarTwoJet.joint_stationary_input (hG x hx) hJ₁ (hJ x hx)
    (old_base_slice_hasDerivAt hF hG hBase hx)
  convert hC.div_stationary hS one_ne_zero using 1
  · simp
  · change J x + J 0 * (x*deriv F x-F x) = _
    simp only [div_one]
    ring

#print axioms AnalyticScalarTwoJet.joint_stationary_input
#print axioms normalizedRealReturn_iterate_quadratic_jet
#print axioms criticalNormalizedFamily_analytic_jet
end
end FeigenbaumTangency
