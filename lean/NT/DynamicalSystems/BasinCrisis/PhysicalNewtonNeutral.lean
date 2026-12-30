import NT.DynamicalSystems.BasinCrisis.PhysicalNewtonDifferential
import NT.DynamicalSystems.BasinCrisis.PhysicalSheetQuotient
import NT.DynamicalSystems.BasinCrisis.NewtonScaledSlowTransport
import NT.DynamicalSystems.BasinCrisis.PhysicalNormalizedHeight

namespace BasinCrisis
namespace CoupledNewtonData

open Filter
open scoped Topology BoundedContinuousFunction
noncomputable section

def newtonPhysicalSlow {t α : ℝ} (h : 0 < t) (F : NewtonSlowOperatorFrame t α)
    (u : NewtonAnalytic t) (θ : ℝ) : PhysicalSheetInput :=
  physicalDirectionOfNewton (newtonScaledSlowLift F u (stripRealPoint h θ))

def newtonPhysicalTangent {s t : ℝ} (h : 0 < t) (ht : t < s) (k : NewtonAnalyticVector s)
    (θ : ℝ) : PhysicalSheetInput :=
  physicalDirectionOfNewton (newtonVectorEval (newtonLiftTangent ht k) (stripRealPoint h θ))

private theorem newtonEval_real_axis {t : ℝ} (h : 0 < t) {k : NewtonAnalyticVector t}
    (hk : NewtonVectorReal k) (θ : ℝ) :
    star (newtonVectorEval k (stripRealPoint h θ)) = newtonVectorEval k (stripRealPoint h θ) :=
  Prod.ext (Complex.conj_eq_iff_im.mpr (newtonStripReal_value h hk.1 θ))
    (Prod.ext (Complex.conj_eq_iff_im.mpr (newtonStripReal_value h hk.2.1 θ))
      (Complex.conj_eq_iff_im.mpr (newtonStripReal_value h hk.2.2 θ)))

private theorem newtonScaledSlowLift_real_axis {t α : ℝ} (h : 0 < t) {F : NewtonSlowOperatorFrame t α}
    {u : NewtonAnalytic t} (hP : NewtonStripReal F.P) (hu : NewtonStripReal u) (θ : ℝ) :
    star (newtonScaledSlowLift F u (stripRealPoint h θ)) =
      newtonScaledSlowLift F u (stripRealPoint h θ) := by
  let E := newtonAnalyticExp u
  have hE : NewtonStripReal E := newtonStripReal_exp hu
  have hEP := newtonStripReal_value h (newtonStripReal_mul hE hP) θ
  have hE' := newtonStripReal_value h hE θ
  change (E.val (stripRealPoint h θ)*F.P.val (stripRealPoint h θ)).im=0 at hEP
  rw [newtonAnalyticExp_eval] at hEP hE'
  exact Prod.ext (star_zero _) (Prod.ext (Complex.conj_eq_iff_im.mpr hEP) (Complex.conj_eq_iff_im.mpr hE'))

theorem newtonPhysicalSlow_bound {t α : ℝ} (h : 0 < t) (F : NewtonSlowOperatorFrame t α)
    (u : NewtonAnalytic t) (θ : ℝ) : ‖newtonPhysicalSlow h F u θ‖ ≤ Real.exp ‖u.val‖ := by
  let z := stripRealPoint h θ
  have hExp : ‖Complex.exp (u.val z)‖ ≤ Real.exp ‖u.val‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (u.val.norm_coe_le_norm z))
  have hP : ‖F.P.val z‖ ≤ 1 := ((F.P.val.norm_coe_le_norm z).trans F.small).trans (by norm_num)
  apply (physicalDirectionOfNewton_norm_le _).trans
  change max ‖(0:ℂ)‖ (max ‖Complex.exp (u.val z)*F.P.val z‖ ‖Complex.exp (u.val z)‖) ≤ _
  refine max_le (by simp only [norm_zero]; exact (Real.exp_pos _).le) (max_le ?_ hExp)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hP).trans hExp

theorem newtonPhysicalSlow_height {t α : ℝ} (h : 0 < t) (F : NewtonSlowOperatorFrame t α)
    {u : NewtonAnalytic t} (hu : NewtonStripReal u) (θ : ℝ) :
    (newtonPhysicalSlow h F u θ).1.1.2 = Real.exp ((u.val (stripRealPoint h θ)).re) := by
  change (Complex.exp (u.val (stripRealPoint h θ))).re = _
  rw [Complex.exp_re,newtonStripReal_value h hu θ,Real.cos_zero,mul_one]

private theorem newtonPhysicalSlow_height_differentiable {t α : ℝ} (h : 0 < t)
    (F : NewtonSlowOperatorFrame t α) {u : NewtonAnalytic t} (hu : NewtonStripReal u) (θ : ℝ) :
    DifferentiableAt ℝ (fun γ => (newtonPhysicalSlow h F u γ).1.1.2) θ := by
  have hE := (u.property.1.differentiableAt
    ((isOpen_fourierStrip t).mem_nhds (stripRealPoint h θ).property)).hasDerivAt
  have hr := hE.real_of_complex.differentiableAt.exp
  have eqn : (fun γ : ℝ => (newtonPhysicalSlow h F u γ).1.1.2) =
      fun γ : ℝ => Real.exp ((stripExtend u.val (γ:ℂ)).re) := by
    funext γ
    rw [newtonPhysicalSlow_height h F hu γ]
    have hm : (γ:ℂ) ∈ fourierStrip t := (stripRealPoint h γ).property
    rw [stripExtend_apply _ hm]
    rfl
  rw [eqn]
  exact hr

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The genuine Newton slow vector is carried on the physical sheet.
Its height is positive, and its real derivative is neutral modulo the
actual circle tangent, both before and after the graph coordinates. -/
theorem NewtonLimitState.AnalyticRead.physical_neutral_slow
    {s t a α d r C B w τ : ℝ} {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState}
    {x : NewtonLimitState s} (Y : x.AnalyticRead)
    (jets : NewtonUniformSeedJets A a α r C) (hsa : s ≤ a) (hRoomD : d ≤ r)
    (hRoom : dist x (newtonActiveSeed s α) ≤ d) (hd : d < 1) (ht0 : 0 < t) (ht : t < s)
    (hB : 3 ≤ B) (hA : NewtonAmbientReal A) (hReal : x.Real)
    (S : PhysicalSmoothZeroSheet L w τ) (hL : ContDiff ℝ 3 L) (hτ : 0 ≤ τ)
    (hConj : ∀ z : fourierStrip s, A.G (x.tracePath z)=x.traceLift ((z:ℂ)+(α:ℂ)))
    (hSame : ∀ θ : ℝ, L =ᶠ[𝓝 (Y.physicalCircleInput θ)]
      fun p => physicalReadNewton (A.G (physicalInputNewton p))) :
    let I := Y.admitted jets hsa hRoomD hRoom
    let X := newtonSampledColumns I ht α
    ∀ (hy : ∀ z, (1/2:ℝ) ≤ ‖X.tangent.1.val z‖)
    (hn : NearStripNormal t (X.normal hy).stripValues B),
    let F := X.solveSlowFrame α hy hB hn
    let u := newtonRestrict ht.le Y.logScale
    newtonSampleScaleDefect F u = 0 →
    let V := newtonPhysicalSlow ht0 F u
    let K := Y.physicalCircleInput
    let U := newtonPhysicalTangent ht0 ht Y.k
    ∀ θ : ℝ,
      (S.push (K θ) (V θ)).2 = 0 ∧
      0 < (S.push (K θ) (V θ)).1.1.2 ∧
      (∃ b : ℝ,
        fderiv ℝ (sheetCoordinateMap (physicalSheetMap L) S.graph)
          (sheetZeroCoords S.graph (K θ)) (S.push (K θ) (V θ)) =
            S.push (K (θ+α)) (V (θ+α)) + b • S.push (K (θ+α)) (U (θ+α))) ∧
      let Z := sheetZeroCoords S.graph
      let T := sheetCoordinateMap (physicalSheetMap L) S.graph
      let phase := Y.phaseHomeomorph (ht0.trans ht) hd hRoom
      HasDerivAt (fun y : ℝ => physicalNormalizedHeight phase (fun t => (K t).1.1.2)
        (fun t => (V t).1.1.2)
        (T (Z (K θ)+y • (((0,(V θ).1.1.2),(0,0)),0)))) 1 0 := by
  dsimp only
  intro hy hn hzero
  let I := Y.admitted jets hsa hRoomD hRoom
  let X := newtonSampledColumns I ht α
  let F := X.solveSlowFrame α hy hB hn
  let u := newtonRestrict ht.le Y.logScale
  let V := newtonPhysicalSlow ht0 F u
  let K := Y.physicalCircleInput
  let U := newtonPhysicalTangent ht0 ht Y.k
  have hs := ht0.trans ht
  have hkr := Y.embedding_real hReal
  have hI : I.Real := ⟨hA,hkr,hReal.2.2.2.1,hReal.2.2.2.2⟩
  have hX : X.Real := newtonSampledColumns_real (α:=α) hI ht
  have hP : NewtonStripReal F.P := F.slope_real (hX.normal_real (ht:=hy))
  have hu : NewtonStripReal u := newtonStripReal_restrict ht.le (Y.scale_real hReal)
  have hTube (z : fourierStrip s) : x.tracePath z ∈ A.tube := by
    rw [← Y.admitted_tracePath jets hsa hRoomD hRoom z]
    exact I.inTube z.property
  have hOrbit (θ : ℝ) : L (K θ)=Y.physicalCircle (θ+α) := by
    have hval := (hSame θ).eq_of_nhds
    change L (K θ)=physicalReadNewton (A.G (physicalInputNewton (K θ))) at hval
    rw [hval,Y.physicalCircleInput_eq_trace hs hReal θ,hConj]
    change physicalReadNewton (x.traceLift ((θ:ℂ)+(α:ℂ))) =
      physicalReadNewton (newtonLiftEmbedding Y.k ((θ+α:ℝ):ℂ))
    have hm : ((θ+α:ℝ):ℂ) ∈ fourierStrip s := (stripRealPoint hs (θ+α)).property
    rw [← Complex.ofReal_add,Y.lift _ hm]
  have hBound (θ : ℝ) : |(Y.physicalCircle θ).1| ≤ ‖Y.k.2.1.val‖ := by
    have hm : (θ:ℂ) ∈ fourierStrip s := (stripRealPoint hs θ).property
    change |(stripExtend Y.k.2.1.val (θ:ℂ)).re| ≤ _
    rw [stripExtend_apply _ hm]
    exact (Complex.abs_re_le_norm _).trans (Y.k.2.1.val.norm_coe_le_norm _)
  have hp (θ : ℝ) : (K θ).2 = S.graph (K θ).1 :=
    S.contains_rotating_circle Y.physicalCircle _ α _ hOrbit hBound θ
  have hf (θ : ℝ) : physicalSheetMap L (K θ)=K (θ+α) := by
    change (((L (K θ)).2,_),(L (K θ)).1)=_
    rw [hOrbit]
    rfl
  have htang (θ : ℝ) : (S.push (K θ) (U θ)).2=0 :=
    S.push_curve_tangent hp (Y.physicalCircleInput_hasDerivAt
      (newtonLiftEmbedding_hasDerivAt ht Y.k (stripRealPoint ht0 θ)))
  have hcarry (θ : ℝ) : ∃ b : ℝ,
      fderiv ℝ (physicalSheetMap L) (K θ) (V θ) = V (θ+α) + b • U (θ+α) := by
    let z := stripRealPoint ht0 θ
    let v := newtonScaledSlowLift F u z
    have hin : physicalInputNewton (K θ) ∈ A.tube := by
      rw [Y.physicalCircleInput_eq_trace hs hReal θ]
      exact hTube _
    have he := physicalSheetMap_fderiv_read_germ hin (hSame θ) v (newtonScaledSlowLift_real_axis ht0 hP hu θ)
    have hEq : physicalInputNewton (K θ) = newtonLiftPath I.k I.μ I.ν z := by
      rw [Y.physicalCircleInput_eq_trace hs hReal θ]
      change x.tracePath (stripInclusion ht.le z) = _
      exact (Y.admitted_tracePath jets hsa hRoomD hRoom (stripInclusion ht.le z)).symm
    obtain ⟨b,hb⟩ := newton_sampled_scaled_slow_transport (α:=α) I ht hy hB hn u hzero z
    change A.first (newtonLiftPath I.k I.μ I.ν z) (v,0,0) =
      newtonScaledSlowLift F u (stripTranslation t α z) + b • newtonVectorEval X.tangent z at hb
    change fderiv ℝ (physicalSheetMap L) (K θ) (V θ) =
      physicalDirectionOfNewton (A.first (physicalInputNewton (K θ)) (v,0,0)) at he
    rw [hEq,hb,map_add,physicalDirectionOfNewton_scale b _ (newtonEval_real_axis ht0 hX.tangent θ)] at he
    have e : stripTranslation t α z = stripRealPoint ht0 (θ+α) :=
      stripTranslation_realPoint ht0 α θ
    rw [e] at he
    have hT : newtonVectorEval X.tangent z =
        newtonVectorEval (newtonLiftTangent ht Y.k) (stripRealPoint ht0 (θ+α)) := by
      change newtonVectorEval (newtonVectorShift t α (newtonLiftTangent ht Y.k)) z = _
      rw [newtonVectorShift_eval,e]
    rw [hT] at he
    exact ⟨b.re,he⟩
  choose b hb using hcarry
  intro θ
  let f := fun n : ℕ => θ+(n:ℝ)*α
  have he (n : ℕ) : f (n+1)=f n+α := by
    dsimp only [f]
    push_cast
    ring
  have hslowT : (S.push (K θ) (V θ)).2=0 := by
    have hh := S.bounded_quotient_on_sheet hL hτ (K ∘ f) (V ∘ f)
      (fun n => b (f (n-1)) • U (f n)) (Real.exp ‖u.val‖)
      (fun n => hp (f n)) ?_ ?_ ?_ (fun n => newtonPhysicalSlow_bound ht0 F u (f n)) 0
    · simpa only [Function.comp_apply,f,Nat.cast_zero,zero_mul,add_zero] using hh
    · intro n
      simpa only [Function.comp_apply,he] using (hf (f n)).symm
    · intro n
      simp only [Function.comp_apply,Nat.add_sub_cancel,he, hb]
    · intro n
      change ((fderiv ℝ (sheetZeroCoords S.graph) (K (f n)))
        (b (f (n-1)) • U (f n))).2 = 0
      rw [map_smul]
      change b (f (n-1)) * (S.push (K (f n)) (U (f n))).2 = 0
      rw [htang,mul_zero]
  let Z := sheetZeroCoords S.graph
  let T := sheetCoordinateMap (physicalSheetMap L) S.graph
  let Kc := Z ∘ K
  let Vc := fun t => S.push (K t) (V t)
  let Uc := fun t => S.push (K t) (U t)
  have hvcenter (t : ℝ) : (Vc t).1=(V t).1 := by
    change (S.push (K t) (V t)).1 = _
    rw [S.push_apply]
  have hucenter (t : ℝ) : (Uc t).1=(U t).1 := by
    change (S.push (K t) (U t)).1 = _
    rw [S.push_apply]
  have hTransport : fderiv ℝ T (Kc θ) (Vc θ) = Vc (θ+α)+b θ • Uc (θ+α) := by
    have hh := S.push_forward hL (K θ) (V θ)
    rw [hf,hb] at hh
    change (fderiv ℝ (sheetZeroCoords S.graph) (K (θ+α))) (V (θ+α)+b θ • U (θ+α)) = _ at hh
    rw [map_add,map_smul] at hh
    exact hh.symm
  have hpos (t : ℝ) : 0 < (V t).1.1.2 := by
    rw [newtonPhysicalSlow_height ht0 F hu t]
    exact Real.exp_pos _
  refine ⟨hslowT, ?_,⟨b θ,hTransport⟩,?_⟩
  · change 0 < (Vc θ).1.1.2
    rw [hvcenter]
    exact hpos θ
  have hZ : Differentiable ℝ Z := by
    have hh := S.smooth.differentiable (by norm_num)
    unfold Z sheetZeroCoords
    fun_prop
  have hTc := (S.straightened hL).1.differentiable (by norm_num)
  have hKc : T (Kc θ)=Kc (θ+α) := by
    change T (Z (K θ))=Z (K (θ+α))
    rw [← hf]
    unfold T Z sheetCoordinateMap sheetGraphCoords sheetZeroCoords
    simp only [Function.comp_apply,sub_add_cancel]
  have hU (t : ℝ) : HasDerivAt Kc (Uc t) t :=
    ((hZ (K t)).hasFDerivAt).comp_hasDerivAt t
      (Y.physicalCircleInput_hasDerivAt (newtonLiftEmbedding_hasDerivAt ht Y.k (stripRealPoint ht0 t)))
  have hUn (t : ℝ) : (U t).1.1.1 ≠ 0 := by
    let z := stripRealPoint ht0 (t-α)
    let zz := stripRealPoint ht0 t
    let W := newtonVectorEval (newtonLiftTangent ht Y.k) zz
    have e : stripTranslation _ α z = zz := by
      unfold z zz
      rw [stripTranslation_realPoint,sub_add_cancel]
    have hnn : (newtonVectorEval X.tangent z).1 ≠ 0 := X.tangent_nonzero hy z
    have ht' : newtonVectorEval X.tangent z=W := by
      change newtonVectorEval (newtonVectorShift _ α (newtonLiftTangent ht Y.k)) z=_
      rw [newtonVectorShift_eval,e]
    rw [ht'] at hnn
    have hr := congrArg Prod.fst (newtonEval_real_axis ht0 (newtonLiftTangent_real ht hkr) t)
    change star W.1=W.1 at hr
    intro hn
    change W.1.re=0 at hn
    exact hnn (Complex.ext (by simpa only [Complex.zero_re] using hn)
      (by simpa only [Complex.zero_im] using Complex.conj_eq_iff_im.mp hr))
  have hVzero : (Vc (θ+α)).1.1.1=0 := by
    rw [hvcenter]
    rfl
  have hh :
      HasDerivAt (fun y : ℝ =>
        physicalNormalizedHeight (Y.phaseHomeomorph hs hd hRoom) (fun t => (Kc t).1.1.2)
          (fun t => (Vc t).1.1.2) (T (Kc θ+y • Vc θ))) 1 0 :=
    physicalNormalizedHeight_unit_transport (hTc (Kc θ)) hKc hTransport (fun _ => rfl)
      (hU (θ+α)) (by rw [hucenter]; exact hUn _) hVzero
      (by
        have e : (fun t => (Vc t).1.1.2)=(fun t => (V t).1.1.2) :=
          funext fun t => congrArg (fun p : PhysicalSheetCenter => p.1.2) (hvcenter t)
        rw [e]
        exact newtonPhysicalSlow_height_differentiable ht0 F hu _)
      (by rw [hvcenter]; exact (hpos _).ne')
  have hvertical : Vc θ = (((0,(V θ).1.1.2),(0,0)),0) :=
    Prod.ext (by rw [hvcenter]; rfl) hslowT
  change HasDerivAt (fun y : ℝ => physicalNormalizedHeight (Y.phaseHomeomorph hs hd hRoom)
    (fun t => (K t).1.1.2) (fun t => (V t).1.1.2)
    (T (Kc θ+y • (((0,(V θ).1.1.2),(0,0)),0)))) 1 0
  rw [← hvertical]
  have eh : (fun t => (K t).1.1.2)=(fun t => (Kc t).1.1.2) := rfl
  have ev : (fun t => (V t).1.1.2)=(fun t => (Vc t).1.1.2) :=
    funext fun t => (congrArg (fun p : PhysicalSheetCenter => p.1.2) (hvcenter t)).symm
  rw [eh,ev]
  exact hh

#print axioms NewtonLimitState.AnalyticRead.physical_neutral_slow

end
end CoupledNewtonData
end BasinCrisis
