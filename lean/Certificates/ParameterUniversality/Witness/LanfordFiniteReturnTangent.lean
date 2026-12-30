import Witness.LanfordJetDoeblin
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace FeigenbaumTangency
open Set Function
noncomputable section

/-- Differentiate a jointly differentiable family on a moving input.
The two factors of the product give exactly the two partial derivatives. -/
private theorem real_family_on_moving_input_hasDerivAt
    {G : ℝ×ℝ → ℝ} {Y : ℝ→ℝ} {y d b c : ℝ}
    (hG : DifferentiableAt ℝ G (0,y))
    (hY : HasDerivAt Y d 0) (hy : Y 0=y)
    (ht : HasDerivAt (fun t => G (t,y)) b 0)
    (hx : HasDerivAt (fun x => G (0,x)) c y) :
    HasDerivAt (fun t => G (t,Y t)) (b+c*d) 0 := by
  let D := fderiv ℝ G (0,y)
  have hD : HasFDerivAt G D (0,y) := hG.hasFDerivAt
  have h₁ : D (1,0)=b := by
    have h := hD.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 y)) rfl
    exact h.unique ht
  have h₂ : D (0,1)=c := by
    have h := hD.comp_hasDerivAt_of_eq y ((hasDerivAt_const y (0:ℝ)).prodMk (hasDerivAt_id y)) rfl
    exact h.unique hx
  have h₃ : D (1,d)=b+c*d := by
    rw [show ((1:ℝ),d)=(1,0)+d • ((0:ℝ),(1:ℝ)) by simp [Prod.smul_mk],
      map_add,map_smul,h₁,h₂,smul_eq_mul,mul_comm d c]
  have h := hD.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0:ℝ)).prodMk hY)
    (show ((0:ℝ),y)=(0,Y 0) by rw [hy])
  exact h₃ ▸ h

private def returnFamily (G : ℝ×ℝ → ℝ) (z : ℝ×ℝ) : ℝ :=
  normalizedRealReturn (fun x => G (z.1,x)) z.2

private theorem returnFamily_differentiableAt {G : ℝ×ℝ → ℝ} {x : ℝ}
    (h1 : DifferentiableAt ℝ G (0,1)) (hs : G (0,1) ≠ 0)
    (hu : DifferentiableAt ℝ G (0,G (0,1)*x))
    (hv : DifferentiableAt ℝ G (0,G (0,G (0,1)*x))) :
    DifferentiableAt ℝ (returnFamily G) (0,x) := by
  let s : ℝ×ℝ → ℝ := fun z => G (z.1,1)
  have hd : DifferentiableAt ℝ s (0,x) :=
    h1.comp (0,x) (differentiableAt_fst.prodMk (differentiableAt_const _))
  let u : ℝ×ℝ → ℝ := fun z => s z*z.2
  have hdU : DifferentiableAt ℝ u (0,x) := hd.mul differentiableAt_snd
  let v : ℝ×ℝ → ℝ := fun z => G (z.1,u z)
  have hdV : DifferentiableAt ℝ v (0,x) :=
    hu.comp (0,x) (differentiableAt_fst.prodMk hdU)
  have hdW : DifferentiableAt ℝ (fun z : ℝ×ℝ => G (z.1,v z)) (0,x) :=
    hv.comp (0,x) (differentiableAt_fst.prodMk hdV)
  change DifferentiableAt ℝ (fun z : ℝ×ℝ => G (z.1,v z)/s z) (0,x)
  simpa only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using hdW.mul (hd.inv hs)

/-- The derivative of the exact real normalized return along a
jointly differentiable family, with the base identified only on the old interval. -/
private theorem returnFamily_hasDerivAt {G : ℝ×ℝ → ℝ} {F J : ℝ→ℝ} {x : ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hs : F 1≠0)
    (hBase : EqOn (fun y => G (0,y)) F (Icc (-1) 1))
    (hG : ∀ y∈Icc (-1:ℝ) 1, DifferentiableAt ℝ G (0,y))
    (hJ : ∀ y∈Icc (-1:ℝ) 1, HasDerivAt (fun t => G (t,y)) (J y) 0)
    (hxU : F 1*x ∈ Icc (-1:ℝ) 1) (hxV : F (F 1*x) ∈ Icc (-1:ℝ) 1) :
    HasDerivAt (fun t => returnFamily G (t,x)) (normalizedRealReturnTangent F J x) 0 := by
  let s := fun t : ℝ => G (t,1)
  let U := fun t : ℝ => s t*x
  let V := fun t : ℝ => G (t,U t)
  have hS : HasDerivAt s (J 1) 0 := hJ 1 (by norm_num)
  have hs₀ : s 0=F 1 := hBase (by norm_num)
  have hu : U 0=F 1*x := congrArg (· * x) hs₀
  have hv : V 0=F (F 1*x) := by
    change G (0,U 0)=_
    rw [hu]
    exact hBase hxU
  have hSpace {w : ℝ} (hw : w∈Icc (-1:ℝ) 1) :
      HasDerivAt (fun y => G (0,y)) (deriv F w) w := by
    have hPartial := (hG w hw).hasFDerivAt.comp_hasDerivAt_of_eq w
      ((hasDerivAt_const w (0:ℝ)).prodMk (hasDerivAt_id w)) rfl
    have hF' := (hF.differentiable (by simp [shapeSmoothOrder]) w).hasDerivAt
    have hWithin := hF'.hasDerivWithinAt.congr_of_mem (fun x hx => hBase hx) hw
    have huq := uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1) w hw
    have hd : fderiv ℝ G (0,w) (0,1) = deriv F w :=
      (hPartial.hasDerivWithinAt.derivWithin huq).symm.trans (hWithin.derivWithin huq)
    exact hd ▸ hPartial
  have hV := real_family_on_moving_input_hasDerivAt (hG _ hxU)
    (hS.mul_const x) hu (hJ _ hxU) (hSpace hxU)
  have hW := real_family_on_moving_input_hasDerivAt (hG _ hxV)
    hV hv (hJ _ hxV) (hSpace hxV)
  have hValue : G (0,G (0,s 0*x)) = F (F (F 1*x)) := by
    change G (0,V 0)=_
    rw [hv]
    exact hBase hxV
  have hD := hW.div hS (hs₀ ▸ hs)
  convert hD using 1
  rw [hValue]
  simp only [normalizedRealReturnTangent_apply,normalizedRealReturn,hs₀]
  field_simp
  ring

/-- The product-family differentiation rule propagates through every
finite iterate at the actual base map, without a Banach-space differentiability
hypothesis for the nonlinear return in the same jet norm. -/
theorem normalizedRealReturn_iterate_hasDerivAt
    {F h : ℝ→ℝ} {G : ℝ×ℝ → ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hs : F 1≠0)
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1) 1))
    (hU : MapsTo (fun x => F 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hV : MapsTo (fun x => F (F 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hBase : EqOn (fun y => G (0,y)) F (Icc (-1) 1))
    (hG : ∀ y∈Icc (-1:ℝ) 1, DifferentiableAt ℝ G (0,y))
    (hh : ∀ y∈Icc (-1:ℝ) 1, HasDerivAt (fun t => G (t,y)) (h y) 0)
    (n : ℕ) {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) :
    HasDerivAt (fun t => ((normalizedRealReturn^[n]) (fun y => G (t,y))) x)
      (((normalizedRealReturnTangent F)^[n]) h x) 0 := by
  let I := Icc (-1:ℝ) 1
  have h1 : (1:ℝ)∈I := by simp [I]
  let K := fun n (z : ℝ×ℝ) => ((normalizedRealReturn^[n]) (fun y => G (z.1,y))) z.2
  have hK (m : ℕ) : K (m+1)=returnFamily (K m) := by
    funext z
    simp only [K,returnFamily,Function.iterate_succ_apply']
  have hAll (m : ℕ) :
      EqOn (fun y => K m (0,y)) F I ∧
      (∀ y∈I, DifferentiableAt ℝ (K m) (0,y)) ∧
      ∀ y∈I, HasDerivAt (fun t => K m (t,y)) (((normalizedRealReturnTangent F)^[m]) h y) 0 := by
    induction m with
    | zero => exact ⟨hBase,hG,hh⟩
    | succ m IH =>
      obtain ⟨hb,hd,ht⟩ := IH
      have hEq (y : ℝ) (hy : y∈I) : K m (0,y)=F y := hb hy
      have hs' : K m (0,1)≠0 := hEq 1 h1 ▸ hs
      rw [hK]
      refine ⟨?_,?_,?_⟩
      · intro y hy
        change K m (0,K m (0,K m (0,1)*y))/K m (0,1)=F y
        rw [hEq 1 h1,hEq _ (hU hy),hEq _ (hV hy)]
        exact hFix hy
      · intro y hy
        apply returnFamily_differentiableAt (hd 1 h1) hs'
        · rw [hEq 1 h1]
          exact hd _ (hU hy)
        · rw [hEq 1 h1,hEq _ (hU hy)]
          exact hd _ (hV hy)
      · intro y hy
        rw [Function.iterate_succ_apply']
        exact returnFamily_hasDerivAt hF hs hb hd ht (hU hy) (hV hy)
  exact (hAll n).2.2 x hx

#print axioms normalizedRealReturn_iterate_hasDerivAt
end
end FeigenbaumTangency
