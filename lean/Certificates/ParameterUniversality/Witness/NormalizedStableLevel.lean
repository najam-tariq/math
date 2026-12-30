import Witness.DeepReturnRigidity

/-! Normalization of the local smooth stable-level tests. -/

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- Normalize the critical value by a scalar conjugacy. -/
def normalizeCriticalValue (F : ℝ→ℝ) (x : ℝ) : ℝ := F (F 0*x)/F 0

/-- Tangent of the scalar critical-value normalization. -/
def normalizedMapTangent (F : ℝ→ℝ) : (ℝ→ℝ) →ₗ[ℝ] (ℝ→ℝ) where
  toFun h := fun x => h x+h 0*(x*deriv F x-F x)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

theorem normalizeCriticalValue_affine_hasDerivAt
    {F h : ℝ→ℝ} {x : ℝ} (hF0 : F 0=1)
    (hF : DifferentiableAt ℝ F x) (hh : DifferentiableAt ℝ h x) :
    HasDerivAt (fun t => normalizeCriticalValue (fun y => F y+t*h y) x)
      (normalizedMapTangent F h x) 0 := by
  let d := fun t : ℝ => F 0+t*h 0
  let y := fun t : ℝ => d t*x
  have hd : HasDerivAt d (h 0) 0 := by
    simpa only [d,id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (h 0)).const_add (F 0)
  have hY : HasDerivAt y (h 0*x) 0 := hd.mul_const _
  have hy0 : y 0=x := by simp [y,d,hF0]
  have hFt : HasDerivAt (fun t => F (y t)) (deriv F x*(h 0*x)) 0 :=
    HasDerivAt.comp_of_eq 0 hF.hasDerivAt hY hy0.symm
  have hht : HasDerivAt (fun t => h (y t)) (deriv h x*(h 0*x)) 0 :=
    HasDerivAt.comp_of_eq 0 hh.hasDerivAt hY hy0.symm
  have hN := hFt.add ((hasDerivAt_id (0:ℝ)).mul hht)
  have hdz : d 0≠0 := by simp [d,hF0]
  have hf := hN.div hd hdz
  convert hf using 1
  have he : d 0=1 := by simp [d,hF0]
  simp only [normalizedMapTangent,Pi.add_apply,Pi.mul_apply,hy0,id_eq,zero_mul,add_zero,
    he,one_mul,mul_one,one_pow,div_one]
  change h x+h 0*(x*deriv F x-F x)=_
  ring

theorem normalizedMapTangent_zero {F h : ℝ→ℝ} (hF0 : F 0=1) :
    normalizedMapTangent F h 0=0 := by
  change h 0+h 0*(0*deriv F 0-F 0)=_
  rw [hF0]
  ring

theorem normalizedMapTangent_eq_self {F h : ℝ→ℝ} (hh : h 0=0) :
    normalizedMapTangent F h=h := by
  funext x
  change h x+h 0*(x*deriv F x-F x)=_
  rw [hh,zero_mul,add_zero]

theorem normalizedMapTangent_even {F h : ℝ→ℝ} (hF : Function.Even F) (hh : Function.Even h) :
    Function.Even (normalizedMapTangent F h) := by
  intro x
  change h (-x)+h 0*((-x)*deriv F (-x)-F (-x))=h x+h 0*(x*deriv F x-F x)
  rw [hh,hF,even_derivative_odd hF x,neg_mul_neg]

theorem normalizedMapTangent_on_old {F f g : ℝ→ℝ}
    (h : EqOn f g (Icc (-1:ℝ) 1)) :
    EqOn (normalizedMapTangent F f) (normalizedMapTangent F g) (Icc (-1:ℝ) 1) := by
  intro x hx
  have h0 : f 0=g 0 := h (by norm_num)
  change f x+f 0*(x*deriv F x-F x)=g x+g 0*(x*deriv F x-F x)
  rw [h hx,h0]

theorem normalizedMapTangent_smooth {F h : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hh : ContDiff ℝ shapeSmoothOrder h) :
    ContDiff ℝ shapeSmoothOrder (normalizedMapTangent F h) := by
  have hD : ContDiff ℝ shapeSmoothOrder (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  exact hh.add (contDiff_const.mul ((contDiff_id.mul hD).sub hF))

/-- The normalization tangent costs only a finite factor in
each real jet norm, with no loss in the differentiation order. -/
theorem normalizedMapTangent_jetBound (F : ℝ→ℝ)
    (hF : ContDiff ℝ shapeSmoothOrder F) (r : ℕ) :
    ∃ M≥1, ∀ h : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder h → ∀ E≥0,
      FiniteJetBound r h (Icc (-1:ℝ) 1) E →
      FiniteJetBound r (normalizedMapTangent F h) (Icc (-1:ℝ) 1) (M*E) := by
  let q := fun x => x*deriv F x-F x
  have hD : ContDiff ℝ shapeSmoothOrder (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  have hq : ContDiff ℝ shapeSmoothOrder q := (contDiff_id.mul hD).sub hF
  obtain ⟨C,hC,hCJ⟩ := exists_finite_jet_bound hq r (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  refine ⟨1+C,by linarith only [hC],fun h hh E hE hJet i hi x hx => ?_⟩
  have h0 : |h 0| ≤ E := by
    have hh := hJet 0 (Nat.zero_le _) 0 (by norm_num)
    simpa only [iteratedDeriv_zero] using hh
  have hn : (i:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  have hfJ := (hh.of_le hn).contDiffAt (x:=x)
  have hmul : ContDiff ℝ shapeSmoothOrder (fun y => h 0*q y) := contDiff_const.mul hq
  have hgJ := (hmul.of_le hn).contDiffAt (x:=x)
  change |iteratedDeriv i (fun y => h y+h 0*q y) x| ≤ _
  rw [iteratedDeriv_fun_add hfJ hgJ,iteratedDeriv_const_mul_field]
  calc
    _ ≤ |iteratedDeriv i h x|+|h 0*iteratedDeriv i q x| := abs_add_le _ _
    _ ≤ E+E*C := by
      rw [abs_mul]
      exact add_le_add (hJet i hi x hx) (mul_le_mul h0 (hCJ i hi x hx) (abs_nonneg _) hE)
    _ = _ := by ring

/-- Pull a bounded normal on the normalized real chart back
to the original maps. A detecting normalized even direction
still detects the pulled-back normal. -/
theorem normalization_pullback_normal
    {F : ℝ→ℝ} (hF : ContDiff ℝ shapeSmoothOrder F)
    (L₀ : (ℝ→ℝ)→ₗ[ℝ] ℝ) {r : ℕ} {B : ℝ} (hB : 0≤B)
    (hL : JetBoundedNormal L₀ r (Icc (-1:ℝ) 1) B)
    (hLoc : ∀ f g, EqOn f g (Icc (-1:ℝ) 1) → L₀ f=L₀ g)
    {h : ℝ→ℝ} (hh : ContDiff ℝ shapeSmoothOrder h) (hEven : Function.Even h)
    (hNorm : h 0=0) (hDetect : L₀ h≠0) :
    let L := L₀.comp (normalizedMapTangent F)
    (∃ B'≥0, JetBoundedNormal L r (Icc (-1:ℝ) 1) B') ∧
    (∀ f g, EqOn f g (Icc (-1:ℝ) 1) → L f=L g) ∧
    ∃ f, ContDiff ℝ shapeSmoothOrder f ∧ Function.Even f ∧ L f≠0 := by
  obtain ⟨M,hM,hJ⟩ := normalizedMapTangent_jetBound F hF r
  have hM0 : 0≤M := by linarith only [hM]
  let L := L₀.comp (normalizedMapTangent F)
  refine ⟨⟨B*M,mul_nonneg hB hM0,fun f hf E hE hJet => ?_⟩,?_,⟨h,hh,hEven,?_⟩⟩
  · change |L₀ (normalizedMapTangent F f)|≤B*M*E
    rw [mul_assoc]
    exact hL _ (normalizedMapTangent_smooth hF hf) _ (mul_nonneg hM0 hE) (hJ f hf E hE hJet)
  · intro f g hfg
    exact hLoc _ _ (normalizedMapTangent_on_old hfg)
  · change L₀ (normalizedMapTangent F h)≠0
    rwa [normalizedMapTangent_eq_self hNorm]

/-- A differentiable scalar defining function for the real
stable chart annihilates local postcomposition fields once
exact deep-return invariance is identified with its level.
The two hypotheses below state that remaining chart input
only locally, along differentiable affine directions. -/
theorem local_normal_vanishes_off_cantor_of_deep_level
    {F ψ W U : ℝ→ℝ} {a : ℝ} (R : TangencyRightBranch F ψ a)
    (C : SquarePushforwardChart F ψ W U (-a) 1)
    (hFa : a < F a) (hFixed : ∀ x∈Icc (-a) 1, F (F (-a*x))= -a*F x)
    (hOne : (1:ℝ)∈realFeigenbaumCantor F a)
    (θ : (ℝ→ℝ)→ℝ) (L₀ : (ℝ→ℝ)→ₗ[ℝ] ℝ)
    (hDiff : ∀ h : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder h → Function.Even h → h 0=0 →
      HasDerivAt (fun t => θ (fun x => F x+t*h x)) (L₀ h) 0)
    (hLevel : ∀ h : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder h → Function.Even h → h 0=0 →
      let S := fun x : ℝ => -a*x
      ∀ᶠ t in 𝓝 (0:ℝ),
        (∃ n : ℕ, EqOn (((fun x => F x+t*h x)^[2^n]) ∘ (S^[n]))
          ((S^[n]) ∘ F) (Icc (-a) 1)) →
        θ (fun x => F x+t*h x)=θ F)
    {k : ℝ→ℝ} {O : Set ℝ} (hk : ContDiff ℝ shapeSmoothOrder k) (hO : IsOpen O)
    (hK : realFeigenbaumCantor F a ⊆ O) (hZero : EqOn k 0 O) :
    L₀ (k ∘ F)=0 := by
  let h := k ∘ F
  have hs : ContDiff ℝ shapeSmoothOrder h := hk.comp R.smoothF
  have hEven : Function.Even h := fun x => congrArg k (C.evenF x)
  have h0 : h 0=0 := by
    change k (F 0)=0
    rw [R.critical_value]
    exact hZero (hK hOne)
  obtain ⟨n,hn⟩ := (R.real_cantor_postcomposition_same_deep_returns C hFa hFixed hO hK hZero).exists
  have ht : (fun t => θ (fun x => F x+t*h x)) =ᶠ[𝓝 (0:ℝ)] (fun _ => θ F) := by
    filter_upwards [hLevel h hs hEven h0] with t ht
    exact ht ⟨n,hn t⟩
  exact (hDiff h hs hEven h0).unique ((hasDerivAt_const 0 (θ F)).congr_of_eventuallyEq ht)

#print axioms normalizeCriticalValue_affine_hasDerivAt
#print axioms normalizedMapTangent_even
#print axioms normalizedMapTangent_on_old
#print axioms normalizedMapTangent_jetBound
#print axioms normalization_pullback_normal
#print axioms local_normal_vanishes_off_cantor_of_deep_level

theorem oddQuadraticInverse_smoothAt {v : ℝ → ℝ}
    (hvS : ContDiff ℝ shapeSmoothOrder v) {y : ℝ} (hy : y ∈ Icc (-1) 1)
    :
    ContDiffAt ℝ shapeSmoothOrder (fun z : ℝ×ℝ => oddQuadraticInverse v z.1 z.2) (0,y) ∧
      oddQuadraticInverse v 0 y=y ∧
      (fun z : ℝ×ℝ => oddQuadraticCoordinate v z.1 (oddQuadraticInverse v z.1 z.2))
        =ᶠ[𝓝 (0,y)] Prod.snd := by
  let p : ℝ×ℝ := (0,y)
  let J := fun z : ℝ×ℝ => (z.1,oddQuadraticCoordinate v z.1 z.2)
  have hJ0 : J p=p := by simp [J,p]
  let A := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ ℝ)
    (v y • ContinuousLinearMap.id ℝ ℝ)
  let c := fun x : ℝ => (1/2)*(deriv v x*v x)
  have hD : ContDiff ℝ shapeSmoothOrder (deriv v) := (contDiff_infty_iff_deriv.mp hvS).2
  have hc : ContDiff ℝ shapeSmoothOrder c := contDiff_const.mul (hD.mul hvS)
  have hJs : ContDiff ℝ shapeSmoothOrder J := by
    change ContDiff ℝ shapeSmoothOrder
      (fun z : ℝ×ℝ => (z.1,z.2+z.1*v z.2+(z.1*z.1)*c z.2))
    exact contDiff_fst.prodMk ((contDiff_snd.add
      (contDiff_fst.mul (hvS.comp contDiff_snd))).add
      ((contDiff_fst.mul contDiff_fst).mul (hc.comp contDiff_snd)))
  have hJa : ContDiffAt ℝ shapeSmoothOrder J p := hJs.contDiffAt
  have hJd : HasFDerivAt J (A : ℝ×ℝ →L[ℝ] ℝ×ℝ) p := by
    have hF : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
    have hS : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
    have hV := ((hvS.differentiable (by simp [shapeSmoothOrder]) y)).hasFDerivAt.comp p hS
    have hTv := hF.mul hV
    have hT2 := hF.mul hF
    have hVd := ((hc.differentiable (by simp [shapeSmoothOrder]) y)).hasFDerivAt.comp p hS
    have hQuad := hT2.mul hVd
    have hCalc := hF.prodMk ((hS.add hTv).add hQuad)
    convert hCalc using 1
    ext <;> simp [A,p,ContinuousLinearEquiv.skewProd_apply]
  let E := hJa.toOpenPartialHomeomorph J hJd (by simp [shapeSmoothOrder])
  have hpS : p∈E.source := hJa.mem_toOpenPartialHomeomorph_source hJd (by simp [shapeSmoothOrder])
  have hpT : p∈E.target := by
    have hh : J p ∈ E.target :=
      hJa.image_mem_toOpenPartialHomeomorph_target hJd (by simp [shapeSmoothOrder])
    rwa [hJ0] at hh
  have hEp : E.symm p=p := by
    have hh : E.symm (J p)=p := E.left_inv hpS
    rwa [hJ0] at hh
  have hEa : ContDiffAt ℝ shapeSmoothOrder E.symm p := by
    have hEa0 : ContDiffAt ℝ shapeSmoothOrder E.symm (J p) :=
      hJa.to_localInverse hJd (by simp [shapeSmoothOrder])
    rw [hJ0] at hEa0
    exact hEa0
  have hpI : (E.symm p).2 ∈ Ioo (-2:ℝ) 2 := by
    rw [hEp]
    exact ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have hLift : ∀ᶠ z in 𝓝 p, (E.symm z).2 ∈ Ioo (-2:ℝ) 2 :=
    (continuous_snd.continuousAt.comp hEa.continuousAt).preimage_mem_nhds (isOpen_Ioo.mem_nhds hpI)
  have hMono : ∀ᶠ z in 𝓝 p,
      StrictMonoOn (oddQuadraticCoordinate v z.1) (Icc (-2) 2) := by
    have ht : Tendsto (Prod.fst : ℝ×ℝ → ℝ) (𝓝 p) (𝓝 0) := continuous_fst.continuousAt.tendsto
    exact ht.eventually (oddQuadraticCoordinate_eventually_strictMonoOn hvS)
  have hEv : ∀ᶠ z in 𝓝 p, oddQuadraticInverse v z.1 z.2 = (E.symm z).2 ∧
      oddQuadraticCoordinate v z.1 (oddQuadraticInverse v z.1 z.2) = z.2 := by
    filter_upwards [E.open_target.mem_nhds hpT,hLift,hMono] with z hz hzI hzM
    have h := E.right_inv hz
    change J (E.symm z)=z at h
    have hFirst : (E.symm z).1=z.1 := by
      have hh := congrArg (fun u : ℝ×ℝ => u.1) h
      exact hh
    have hSecond : oddQuadraticCoordinate v z.1 (E.symm z).2=z.2 := by
      have h₂ : oddQuadraticCoordinate v (E.symm z).1 (E.symm z).2=z.2 := congrArg Prod.snd h
      rwa [hFirst] at h₂
    have hI : (E.symm z).2 ∈ Icc (-2:ℝ) 2 := Ioo_subset_Icc_self hzI
    have hEq : oddQuadraticInverse v z.1 z.2=(E.symm z).2 := by
      unfold oddQuadraticInverse
      rw [←hSecond]
      exact hzM.injOn.leftInvOn_invFunOn hI
    exact ⟨hEq,hEq.symm ▸ hSecond⟩
  refine ⟨(contDiffAt_snd.comp p hEa).congr_of_eventuallyEq ?_,?_,hEv.mono (fun _ hz => hz.2)⟩
  · exact hEv.mono (fun _ hz => hz.1)
  · have hEq : (fun z : ℝ×ℝ => oddQuadraticInverse v z.1 z.2) =ᶠ[𝓝 p]
        (fun z : ℝ×ℝ => (E.symm z).2) := hEv.mono (fun _ hz => hz.1)
    exact hEq.eq_of_nhds.trans (congrArg Prod.snd hEp)


theorem oddQuadraticCoordinate_moving_hasDerivAt {v Y : ℝ→ℝ} {d : ℝ}
    (hv : ContDiff ℝ shapeSmoothOrder v) (hY : HasDerivAt Y d 0) :
    HasDerivAt (fun t => oddQuadraticCoordinate v t (Y t))
      (d+v (Y 0)) 0 := by
  let c := fun x : ℝ => (1/2)*(deriv v x*v x)
  have hD : ContDiff ℝ shapeSmoothOrder (deriv v) := (contDiff_infty_iff_deriv.mp hv).2
  have hc : ContDiff ℝ shapeSmoothOrder c := contDiff_const.mul (hD.mul hv)
  have hV := HasDerivAt.comp (h:=Y) (0:ℝ)
    ((hv.differentiable (by simp [shapeSmoothOrder]) (Y 0)).hasDerivAt) hY
  have hC := HasDerivAt.comp (h:=Y) (0:ℝ)
    ((hc.differentiable (by simp [shapeSmoothOrder]) (Y 0)).hasDerivAt) hY
  have ht := hasDerivAt_id (0:ℝ)
  have hf := (hY.add (ht.mul hV)).add ((ht.mul ht).mul hC)
  simpa only [oddQuadraticCoordinate,Function.comp_apply,id_eq,zero_mul,mul_zero,one_mul,add_zero, Pi.mul_apply, c]
    using hf

theorem oddQuadraticInverse_moving_hasDerivAt {v Y : ℝ→ℝ} {y e : ℝ}
    (hv : ContDiff ℝ shapeSmoothOrder v) (hy : y∈Icc (-1) 1)
    (hY : HasDerivAt Y e 0) (hY0 : Y 0=y) :
    HasDerivAt (fun t => oddQuadraticInverse v t (Y t)) (e-v y) 0 := by
  let f := fun t => oddQuadraticInverse v t (Y t)
  obtain ⟨hc,hc0,hEq⟩ := oddQuadraticInverse_smoothAt hv hy
  have hF0 : f 0=y := by change oddQuadraticInverse v 0 (Y 0)=y; rwa [hY0]
  have hC : ContinuousAt (fun t : ℝ => (t,Y t)) 0 :=
    continuousAt_id.prodMk hY.continuousAt
  have hAt : (fun t : ℝ => (t,Y t)) 0=(0,y) := by simp [hY0]
  have hT : Tendsto (fun t : ℝ => (t,Y t)) (𝓝 0) (𝓝 (0,y)) := hAt ▸ hC.tendsto
  have h1 : DifferentiableAt ℝ (fun z : ℝ×ℝ => oddQuadraticInverse v z.1 z.2) (0,y) :=
    hc.differentiableAt (by simp [shapeSmoothOrder])
  have h2 : DifferentiableAt ℝ (fun t : ℝ => (t,Y t)) 0 := differentiableAt_id.prodMk hY.differentiableAt
  rw [← hAt] at h1
  have hF : DifferentiableAt ℝ f 0 := by
    change DifferentiableAt ℝ ((fun z : ℝ×ℝ => oddQuadraticInverse v z.1 z.2) ∘
      (fun t : ℝ => (t,Y t))) 0
    exact DifferentiableAt.comp 0 h1 h2
  have hL := oddQuadraticCoordinate_moving_hasDerivAt hv hF.hasDerivAt
  have he' : (fun t => oddQuadraticCoordinate v t (f t)) =ᶠ[𝓝 (0:ℝ)] Y :=
    hT.eventually hEq
  have hEqD : deriv f 0+v (f 0)=e := (hL.congr_of_eventuallyEq he'.symm).unique hY
  rw [hF0] at hEqD
  have hfv : deriv f 0=e-v y := by linarith only [hEqD]
  exact hfv ▸ hF.hasDerivAt

/-- A smooth normalized odd conjugacy has the infinitesimal
variation used by the map-normal proof, including its
critical-value normalization term. -/
theorem normalized_odd_conjugacy_hasDerivAt {F v : ℝ→ℝ} {x : ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hv : ContDiff ℝ shapeSmoothOrder v)
    (hx : x∈Icc (-1) 1) :
    HasDerivAt (fun t =>
      oddQuadraticCoordinate v t (F (oddQuadraticInverse v t (oddQuadraticCoordinate v t 1*x))) /
        oddQuadraticCoordinate v t 1)
      (v (F x)-deriv F x*v x+v 1*(x*deriv F x-F x)) 0 := by
  let k := fun t => oddQuadraticCoordinate v t 1
  have hK : HasDerivAt k (v 1) 0 := by
    simpa only [add_comm,add_zero,zero_add] using
      oddQuadraticCoordinate_moving_hasDerivAt hv (hasDerivAt_const 0 (1:ℝ))
  let Y := fun t => k t*x
  have hY : HasDerivAt Y (v 1*x) 0 := hK.mul_const _
  have hY0 : Y 0=x := by simp [Y,k]
  let Z := fun t => oddQuadraticInverse v t (Y t)
  have hZ : HasDerivAt Z (v 1*x-v x) 0 := oddQuadraticInverse_moving_hasDerivAt hv hx hY hY0
  have hZ0 : Z 0=x := by
    obtain ⟨_,h0,_⟩ := oddQuadraticInverse_smoothAt hv hx
    change oddQuadraticInverse v 0 (Y 0)=x
    rwa [hY0]
  have hFZ : HasDerivAt (fun t => F (Z t)) (deriv F x*(v 1*x-v x)) 0 :=
    HasDerivAt.comp_of_eq 0 ((hF.differentiable (by simp [shapeSmoothOrder]) x).hasDerivAt)
      hZ hZ0.symm
  have hh := oddQuadraticCoordinate_moving_hasDerivAt hv hFZ
  have hK0 : k 0=1 := by simp [k]
  have hp := hh.div hK (by simp [hK0])
  convert hp using 1
  simp only [hK0,hZ0,oddQuadraticCoordinate_zero,one_pow,mul_one,div_one]
  ring

/-- The normalized conjugacy is the scalar normalization of the
coordinate-conjugate family when the odd coordinate fixes 0. -/
theorem normalized_odd_conjugacy_tangent_formula {F v : ℝ→ℝ}
    (hF0 : F 0=1) (hv0 : v 0=0) :
    let w := fun x => v (F x)-deriv F x*v x
    ∀ x : ℝ, w x+w 0*(x*deriv F x-F x) =
      v (F x)-deriv F x*v x+v 1*(x*deriv F x-F x) := by
  intro w x
  have hw0 : w 0=v 1 := by simp [w,hF0,hv0]
  rw [hw0]

/-- Joint smoothness of the actual normalized odd-conjugacy
curve at zero time on the old interval. -/
theorem normalized_odd_conjugacy_smoothAt {F v : ℝ→ℝ} {x : ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hv : ContDiff ℝ shapeSmoothOrder v)
    (hx : x∈Icc (-1) 1) :
    ContDiffAt ℝ shapeSmoothOrder
      (fun z : ℝ×ℝ =>
        oddQuadraticCoordinate v z.1
          (F (oddQuadraticInverse v z.1 (oddQuadraticCoordinate v z.1 1*z.2))) /
        oddQuadraticCoordinate v z.1 1) (0,x) := by
  let H := fun z : ℝ×ℝ => oddQuadraticCoordinate v z.1 z.2
  let k := fun z : ℝ×ℝ => H (z.1,1)
  have hH : ContDiff ℝ shapeSmoothOrder H := by
    let c := fun x : ℝ => (1/2)*(deriv v x*v x)
    have hD : ContDiff ℝ shapeSmoothOrder (deriv v) := (contDiff_infty_iff_deriv.mp hv).2
    have hc : ContDiff ℝ shapeSmoothOrder c := contDiff_const.mul (hD.mul hv)
    change ContDiff ℝ shapeSmoothOrder (fun z : ℝ×ℝ => z.2+z.1*v z.2+(z.1*z.1)*c z.2)
    exact (contDiff_snd.add (contDiff_fst.mul (hv.comp contDiff_snd))).add
      ((contDiff_fst.mul contDiff_fst).mul (hc.comp contDiff_snd))
  have hk : ContDiff ℝ shapeSmoothOrder k := hH.comp (contDiff_fst.prodMk contDiff_const)
  have hk0 : k (0,x)=1 := by simp [k,H]
  let Z := fun z : ℝ×ℝ => (z.1,k z*z.2)
  have hZ : ContDiff ℝ shapeSmoothOrder Z := contDiff_fst.prodMk (hk.mul contDiff_snd)
  have hZ0 : Z (0,x)=(0,x) := by simp [Z,hk0]
  let V := fun z : ℝ×ℝ => oddQuadraticInverse v z.1 z.2
  have hV : ContDiffAt ℝ shapeSmoothOrder V (0,x) := (oddQuadraticInverse_smoothAt hv hx).1
  rw [←hZ0] at hV
  have hC : ContDiffAt ℝ shapeSmoothOrder (V ∘ Z) (0,x) := hV.comp (0,x) hZ.contDiffAt
  have hFZ : ContDiffAt ℝ shapeSmoothOrder (F ∘ V ∘ Z) (0,x) := hF.contDiffAt.comp (0,x) hC
  have hEnd := hH.contDiffAt.comp (0,x) (contDiffAt_fst.prodMk hFZ)
  exact hEnd.div hk.contDiffAt (by simp)

#print axioms normalized_odd_conjugacy_tangent_formula
#print axioms normalized_odd_conjugacy_smoothAt
#print axioms oddQuadraticInverse_smoothAt
#print axioms normalized_odd_conjugacy_hasDerivAt

def normalizedQuadraticConjugacy (F v : ℝ→ℝ) (t x : ℝ) : ℝ :=
  oddQuadraticCoordinate v t (F (oddQuadraticInverse v t (oddQuadraticCoordinate v t 1*x))) /
    oddQuadraticCoordinate v t 1

/-- The scalar normal obtained from a local normalized chart has
the required Cantor and conjugacy vanishing properties provided
the chart is locally constant along the two actual test curves.
Here the chart hypotheses are differential/geometric inputs. -/
theorem mapNormal_of_normalized_stable_level
    {F ψ W U : ℝ→ℝ} {a : ℝ} (R : TangencyRightBranch F ψ a)
    (C : SquarePushforwardChart F ψ W U (-a) 1)
    (hFa : a < F a) (hFixed : ∀ x∈Icc (-a) 1, F (F (-a*x))= -a*F x)
    (hOne : (1:ℝ)∈realFeigenbaumCantor F a)
    (θ : (ℝ→ℝ)→ℝ) (L₀ : (ℝ→ℝ)→ₗ[ℝ] ℝ)
    {r : ℕ} {B : ℝ} (hB : 0≤B) (hJ : JetBoundedNormal L₀ r (Icc (-1) 1) B)
    (hLoc : ∀ f g, EqOn f g (Icc (-1:ℝ) 1) → L₀ f=L₀ g)
    {h : ℝ→ℝ} (hh : ContDiff ℝ shapeSmoothOrder h) (he : Function.Even h)
    (h0 : h 0=0) (hDet : L₀ h≠0)
    (hDiff : ∀ h : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder h → Function.Even h → h 0=0 →
      HasDerivAt (fun t => θ (fun x => F x+t*h x)) (L₀ h) 0)
    (hLevel : ∀ h : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder h → Function.Even h → h 0=0 →
      let S := fun x : ℝ => -a*x
      ∀ᶠ t in 𝓝 (0:ℝ),
        (∃ n : ℕ, EqOn (((fun x => F x+t*h x)^[2^n]) ∘ (S^[n]))
          ((S^[n]) ∘ F) (Icc (-a) 1)) → θ (fun x => F x+t*h x)=θ F)
    (hDiffConj : ∀ v : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder v → IsOddField v →
      HasDerivAt (fun t => θ (normalizedQuadraticConjugacy F v t))
        (L₀ (normalizedMapTangent F (fun x => v (F x)-deriv F x*v x))) 0)
    (hLevelConj : ∀ v : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder v → IsOddField v →
      ∀ᶠ t in 𝓝 (0:ℝ), θ (normalizedQuadraticConjugacy F v t)=θ F) :
    FeigenbaumMapNormalData F (realFeigenbaumCantor F a)
      (L₀.comp (normalizedMapTangent F)) r := by
  obtain ⟨hBound,hLocal,hDetect⟩ :=
    normalization_pullback_normal R.smoothF L₀ hB hJ hLoc hh he h0 hDet
  refine ⟨hBound,hDetect,hLocal,?_,?_⟩
  · intro k O hk hO hK hz
    have hK0 : (k ∘ F) 0=0 := by
      change k (F 0)=0
      rw [R.critical_value]
      exact hz (hK hOne)
    change L₀ (normalizedMapTangent F (k ∘ F))=0
    rw [normalizedMapTangent_eq_self hK0]
    exact local_normal_vanishes_off_cantor_of_deep_level R C hFa hFixed hOne θ L₀ hDiff hLevel hk hO hK hz
  · intro v hv hOdd
    exact (hDiffConj v hv hOdd).unique
      ((hasDerivAt_const 0 (θ F)).congr_of_eventuallyEq (hLevelConj v hv hOdd))

#print axioms mapNormal_of_normalized_stable_level

end
end FeigenbaumTangency
