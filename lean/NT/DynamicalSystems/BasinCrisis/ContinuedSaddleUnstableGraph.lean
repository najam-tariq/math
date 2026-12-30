import NT.DynamicalSystems.BasinCrisis.EnlargedUpperCone
import NT.DynamicalSystems.BasinCrisis.LocalForwardGraph

namespace BasinCrisis

open Set Function Filter
open scoped Topology NNReal BasinCrisis

noncomputable section

abbrev LocalLiftGraphSpace (p : LiftState) (r ρ : ℝ) :=
  ↥(LocalGraphSpace r p.2 ρ 1)

def liftGraphPoint (p : LiftState) {r ρ : ℝ} (g : LocalLiftGraphSpace p r ρ)
    (x : LocalGraphBase r) : LiftState := (p.1+x.val,g.val x)

/-- The rectangle and the transform whose fixed graph is the specified
local lift graph. This witness travels with laws selected from that graph. -/
def LocalSaddleTransformFor (L : LiftState→LiftState) (p : LiftState) (j : ℤ)
    {r ρ : ℝ} (g : LocalLiftGraphSpace p r ρ) : Prop :=
  r≤ρ/2 ∧
  (∀ x : LocalGraphBase r, ∀ z∈Metric.closedBall p.2 ρ, (p.1+x.val,z)∈liftHeightBand 0 highTop) ∧
  ∃ (κ θ : ℝ≥0) (T : LocalLiftGraphSpace p r ρ→LocalLiftGraphSpace p r ρ)
    (u : LocalLiftGraphSpace p r ρ→C(LocalGraphBase r,LocalGraphBase r)),
    ContractingWith κ T ∧ θ<1 ∧
    (∀ f, StrictMono (u f) ∧ LipschitzWith θ (u f) ∧ ∀ y,
      L (liftGraphPoint p f (u f y))=liftGraphPoint p (T f) y+deckTranslation j 0) ∧
    (∀ f y, y.val=0 → f.val y=p.2 → u f y=y ∧ (T f).val y=p.2) ∧
    IsFixedPt T g ∧ (∀ f, Tendsto (fun n : ℕ => (T^[n]) f) atTop (𝓝 g))

/-- The actual local transform and the backward orbits on its fixed graph. -/
def HasLocalUnstableLiftGraph (L : LiftState→LiftState) (p : LiftState) (j : ℤ) : Prop :=
  ∃ (r ρ : ℝ) (_ : 0<r) (_ : 0<ρ) (g : LocalLiftGraphSpace p r ρ),
    LocalSaddleTransformFor L p j g ∧
    (∀ x : LocalGraphBase r, x.val=0 → liftGraphPoint p g x=p) ∧
    ∀ x : LocalGraphBase r, ∃ b : ℕ→LocalGraphBase r, b 0=x ∧
      (∀ n, L (liftGraphPoint p g (b (n+1)))=liftGraphPoint p g (b n)+deckTranslation j 0) ∧
      Tendsto (fun n => liftGraphPoint p g (b n)) atTop (𝓝 p)

def localUnstableFeedbackRoom (B d : ℝ) : ℝ := (1-d)/(4*(B+1))

theorem localUnstableFeedbackRoom_pos {B d : ℝ} (hB : 0≤B) (hd : d<1) :
    0<localUnstableFeedbackRoom B d :=
  div_pos (sub_pos.mpr hd) (by positivity)

set_option maxHeartbeats 1000000 in
/-- Integrate the actual four derivative blocks on coordinate segments
of a max-norm rectangle around a continued saddle. -/
theorem local_forward_arc_bounds_of_lift_blocks
    {L : LiftState→LiftState} (hL : Differentiable ℝ L) {p : LiftState} {j : ℤ}
    (hFix : L p=p+deckTranslation j 0) {r ρ Λ A B d : ℝ} (hrρ : r≤ρ)
    (hBlock : ∀ q∈Metric.closedBall p ρ,
      Λ≤derivativeBlockA (fderiv ℝ L q) ∧ ‖derivativeBlockB (fderiv ℝ L q)‖≤A ∧
      ‖derivativeBlockC (fderiv ℝ L q)‖≤B ∧ ‖derivativeBlockD (fderiv ℝ L q)‖≤d) :
    LocalForwardArcBounds (fun x z => (L (p.1+x,z)).1-(p.1+(j:ℝ)))
      (fun x z => (L (p.1+x,z)).2) r p.2 ρ Λ A B d := by
  let I := Icc (p.1-r) (p.1+r)
  let K := Metric.closedBall p.2 ρ
  have hin (x : LocalGraphBase r) : p.1+x.val∈I :=
    ⟨by linarith only [x.property.1],by linarith only [x.property.2]⟩
  have hBox (x : ℝ) (hx : x∈I) (z : CenterVector) (hz : z∈K) :
      (x,z)∈Metric.closedBall p ρ := by
    change max (dist x p.1) (dist z p.2)≤ρ
    refine max_le ?_ hz
    rw [Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩).trans hrρ
  have hdh (v : CenterVector) (x : ℝ) :
      HasDerivAt (fun y : ℝ => L (y,v)) (fderiv ℝ L (x,v) (1,0)) x :=
    (hL _).hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id x).prodMk (hasDerivAt_const x v))
  have hdh₁ (v : CenterVector) (x : ℝ) :
      HasDerivAt (fun y : ℝ => (L (y,v)).1) (derivativeBlockA (fderiv ℝ L (x,v))) x :=
    ((ContinuousLinearMap.fst ℝ ℝ CenterVector).hasFDerivAt).comp_hasDerivAt _ (hdh v x)
  have hdh₂ (v : CenterVector) (x : ℝ) :
      HasDerivAt (fun y : ℝ => (L (y,v)).2) (derivativeBlockC (fderiv ℝ L (x,v))) x :=
    ((ContinuousLinearMap.snd ℝ ℝ CenterVector).hasFDerivAt).comp_hasDerivAt _ (hdh v x)
  have hdc (x : ℝ) (v : CenterVector) :
      HasFDerivAt (fun u : CenterVector => L (x,u))
        ((fderiv ℝ L (x,v)).comp (ContinuousLinearMap.inr ℝ ℝ CenterVector)) v :=
    (hL (x,v)).hasFDerivAt.comp v ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
  constructor
  · intro z hz x y hxy
    have hDiff : Differentiable ℝ (fun t : ℝ => (L (t,z)).1) := fun t => (hdh₁ z t).differentiableAt
    have hM := (convex_Icc (𝕜:=ℝ) (p.1-r) (p.1+r)).mul_sub_le_image_sub_of_le_deriv
      hDiff.continuous.continuousOn hDiff.differentiableOn
      (fun t ht => by rw [(hdh₁ z t).deriv]; exact (hBlock _ (hBox t (interior_subset ht) z hz)).1)
      _ (hin x) _ (hin y) (by linarith only [(show x.val≤y.val from hxy)])
    linarith only [hM]
  · intro x z hz w hw
    dsimp
    rw [sub_sub_sub_cancel_right,←Real.norm_eq_abs]
    exact (convex_closedBall p.2 ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun v _ => (hdc (p.1+x.val) v).fst.hasFDerivWithinAt)
      (fun v hv => (hBlock _ (hBox _ (hin x) v hv)).2.1) hw hz
  · intro x y z hz
    rw [dist_eq_norm,show dist x y = ‖(p.1+x.val)-(p.1+y.val)‖ by
      rw [add_sub_add_left_eq_sub]; rfl]
    exact (convex_Icc (𝕜:=ℝ) (p.1-r) (p.1+r)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hdh₂ z t).hasDerivWithinAt) (fun t ht => (hBlock _ (hBox t ht z hz)).2.2.1)
      (hin y) (hin x)
  · intro x z hz w hw
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_closedBall p.2 ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun v _ => (hdc (p.1+x.val) v).snd.hasFDerivWithinAt)
      (fun v hv => (hBlock _ (hBox _ (hin x) v hv)).2.2.2) hw hz
  · exact (hL.continuous.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)).fst.sub continuous_const
  · change (L (p.1+0,p.2)).1-(p.1+(j:ℝ))=0
    rw [add_zero,Prod.mk.eta,hFix]
    simp [deckTranslation]
  · change (L (p.1+0,p.2)).2=p.2
    rw [add_zero,Prod.mk.eta,hFix]
    simp [deckTranslation]

/-- The inverse horizontal parameters are monotone continuous maps, with
a uniform contraction in their argument. -/
theorem LocalForwardArcBounds.forward_inverse_parameter {Z : Type*} [MetricSpace Z]
    {X : ℝ→Z→ℝ} {Y : ℝ→Z→Z} {r ρ Λ A B d τ : ℝ} {c : Z}
    (h : LocalForwardArcBounds X Y r c ρ Λ A B d) (hA : 0≤A) (hP : 0<Λ-A*τ)
    {g : C(LocalGraphBase r,Z)} (hg : g∈LocalGraphSpace r c ρ τ)
    (hExists : ∀ y : LocalGraphBase r, ∃ x : LocalGraphBase r, X x.val (g x)=y.val) :
    ∃ u : C(LocalGraphBase r,LocalGraphBase r), StrictMono u ∧
      LipschitzWith (Real.toNNReal ((Λ-A*τ)⁻¹)) u ∧
      ∀ y, X (u y).val (g (u y))=y.val := by
  choose f hf using hExists
  have hX : StrictMono (fun x : LocalGraphBase r => X x.val (g x)) := by
    intro x y hxy
    have hLow := h.along_graph_lower hA hg x y hxy.le
    have hp := mul_pos hP (sub_pos.mpr (show x.val<y.val from hxy))
    exact sub_pos.mp (hp.trans_le hLow)
  have hMono : StrictMono f := by
    intro x y hxy
    apply hX.lt_iff_lt.mp
    change X (f x).val (g (f x))<X (f y).val (g (f y))
    rwa [hf,hf]
  have hLip : LipschitzWith (Real.toNNReal ((Λ-A*τ)⁻¹)) f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hLo := h.along_graph_dist_lower hA hg (f x) (f y)
    rw [hf,hf] at hLo
    change (Λ-A*τ)*dist (f x) (f y)≤dist x y at hLo
    have hD : dist (f x) (f y)≤dist x y/(Λ-A*τ) := (le_div_iff₀ hP).mpr (by rwa [mul_comm])
    simpa only [Real.coe_toNNReal _ (inv_nonneg.mpr hP.le),div_eq_mul_inv,mul_comm] using hD
  exact ⟨⟨f,hLip.continuous⟩,hMono,hLip,hf⟩

set_option maxHeartbeats 1200000 in
theorem local_unstable_lift_graph_of_blocks
    {L : LiftState→LiftState} (hL : Differentiable ℝ L) {p : LiftState} {j : ℤ}
    (hFix : L p=p+deckTranslation j 0)
    {ρ A B d : ℝ} (hρ : 0<ρ) (hA : 0≤A) (hB : 0≤B) (hd : 0≤d) (hd' : d<1)
    (hSmall : A≤localUnstableFeedbackRoom B d)
    (hBand : Metric.closedBall p ρ⊆liftHeightBand 0 highTop)
    (hBlock : ∀ q∈Metric.closedBall p ρ,
      8*(B+1)≤derivativeBlockA (fderiv ℝ L q) ∧ ‖derivativeBlockB (fderiv ℝ L q)‖≤A ∧
      ‖derivativeBlockC (fderiv ℝ L q)‖≤B ∧ ‖derivativeBlockD (fderiv ℝ L q)‖≤d) :
    HasLocalUnstableLiftGraph L p j := by
  let e := localUnstableFeedbackRoom B d
  have he : 0<e := localUnstableFeedbackRoom_pos hB hd'
  have heEq : e*(4*(B+1))=1-d := div_mul_cancel₀ _ (by positivity)
  have he₁ : e≤1 := by nlinarith only [heEq,hd,mul_nonneg he.le hB]
  let r := e*ρ
  have hr : 0<r := mul_pos he hρ
  have hrρ : r≤ρ := by simpa only [r,one_mul] using mul_le_mul_of_nonneg_right he₁ hρ.le
  let Λ := 8*(B+1)
  have hΛ : 0<Λ := by dsimp [Λ]; positivity
  have hΛ₂ : 2≤Λ := by dsimp [Λ]; linarith only [hB]
  have hE : 1<Λ-A*1 := by
    change A≤e at hSmall
    dsimp [Λ]
    linarith only [he₁,hSmall,hB]
  have hP : 0<Λ-A*1 := zero_lt_one.trans hE
  have hSpan' : r+A*ρ≤2*r := by have := mul_le_mul_of_nonneg_right hSmall hρ.le; dsimp [r]; linarith only [this]
  have hSpan : r+A*ρ≤Λ*r := hSpan'.trans (mul_le_mul_of_nonneg_right hΛ₂ hr.le)
  have hRoom : B*((r+A*ρ)/Λ)+d*ρ≤ρ := by
    have hb : (r+A*ρ)/Λ≤2*r := (div_le_iff₀ hΛ).mpr (hSpan'.trans (by
      have := mul_le_mul_of_nonneg_right (show 1≤Λ by linarith only [hΛ₂]) (show 0≤2*r by positivity)
      linarith only [this]))
    have hBe : B*(2*e)≤1-d := by nlinarith only [heEq,he.le,hd',mul_nonneg he.le hB]
    have hBe' : B*(2*r)≤(1-d)*ρ := by
      dsimp [r]
      nlinarith only [mul_le_mul_of_nonneg_right hBe hρ.le]
    have hMul := mul_le_mul_of_nonneg_left hb hB
    linarith only [hBe',hMul]
  have hSl : B+d*1≤Λ-A*1 := by
    change A≤e at hSmall
    dsimp [Λ]
    linarith only [hB,hd',he₁,hSmall]
  have hSlope : (B+d*1)/(Λ-A*1)≤1 := (div_le_iff₀ hP).mpr (by simpa only [one_mul] using hSl)
  have hContract : d+(B+d*1)*(A/(Λ-A*1))<1 := by
    have hdiv : 0≤A/(Λ-A*1) := div_nonneg hA hP.le
    have h : (B+d*1)*(A/(Λ-A*1))≤A := (mul_le_mul_of_nonneg_right hSl hdiv).trans_eq (by
      rw [mul_comm,div_mul_cancel₀ _ hP.ne'])
    change A≤e at hSmall
    nlinarith only [h,heEq,hSmall,hd',mul_nonneg he.le hB]
  have hBounds := local_forward_arc_bounds_of_lift_blocks hL hFix hrρ hBlock
  obtain ⟨T,hT,hF, g,hg,hCenter,hLim⟩ := hBounds.forward_graph_transform hr hρ.le hA hB hd
    (by norm_num : 0≤(1:ℝ)) hΛ hP hSpan hRoom hSlope hContract
  have hInverse (f : LocalLiftGraphSpace p r ρ) :=
    hBounds.forward_inverse_parameter hA hP f.property (fun y => (hF f y).imp fun _ h => h.1)
  choose u hMono hLip hu using hInverse
  have hθ : Real.toNNReal ((Λ-A*1)⁻¹)<1 := by
    exact_mod_cast (show ((Real.toNNReal ((Λ-A*1)⁻¹)):ℝ)<(1:ℝ) by
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hP.le)]
      exact (inv_lt_one₀ hP).mpr hE)
  have hEq (f : LocalLiftGraphSpace p r ρ) (y : LocalGraphBase r)
      (x : LocalGraphBase r) (hx : (L (p.1+x.val,f.val x)).1-(p.1+(j:ℝ))=y.val) :
      u f y=x := by
    have hh := hBounds.along_graph_dist_lower hA f.property (u f y) x
    rw [hu,hx,sub_self,abs_zero] at hh
    exact dist_eq_zero.mp (le_antisymm (le_of_not_gt fun hn => (mul_pos hP hn).not_ge hh) dist_nonneg)
  have hF' (u : LocalGraphBase r) : ∃ x : LocalGraphBase r,
      (L (p.1+x.val,g.val x)).1-(p.1+(j:ℝ))=u.val ∧ g.val u=(L (p.1+x.val,g.val x)).2 := by
    simpa only [show T g=g from hg] using hF g u
  have hG (f : LocalLiftGraphSpace p r ρ) (y : LocalGraphBase r) :
      L (liftGraphPoint p f (u f y))=liftGraphPoint p (T f) y+deckTranslation j 0 := by
    obtain ⟨x,hx,hy⟩ := hF f y
    rw [hEq f y x hx]
    apply Prod.ext
    · change (L (p.1+x.val,f.val x)).1=p.1+y.val+(j:ℝ)
      linarith only [hx]
    · simpa only [liftGraphPoint,Prod.snd_add,deckTranslation,Int.cast_zero,Prod.mk_zero_zero,add_zero] using hy.symm
  have hAnchor (f : LocalLiftGraphSpace p r ρ) (y : LocalGraphBase r)
      (hy : y.val=0) (hf : f.val y=p.2) : u f y=y ∧ (T f).val y=p.2 := by
    have heq : u f y=y := hEq f y y (by
      rw [hy,add_zero,hf,Prod.mk.eta,hFix]
      simp [deckTranslation])
    refine ⟨heq,?_⟩
    have hh := hG f y
    rw [heq,show liftGraphPoint p f y=p by unfold liftGraphPoint; rw [hy,add_zero,hf],hFix] at hh
    simpa [liftGraphPoint,deckTranslation] using (congrArg Prod.snd hh).symm
  have he₂ : e≤1/2 := by nlinarith only [heEq,hd,mul_nonneg he.le hB]
  have hrHalf : r≤ρ/2 := by
    have h := mul_le_mul_of_nonneg_right he₂ hρ.le
    dsimp only [r]
    linarith only [h]
  have hRect (x : LocalGraphBase r) (z : CenterVector) (hz : z∈Metric.closedBall p.2 ρ) :
      (p.1+x.val,z)∈liftHeightBand 0 highTop := by
    apply hBand
    change max (dist (p.1+x.val) p.1) (dist z p.2)≤ρ
    rw [Real.dist_eq,add_sub_cancel_left]
    exact max_le ((abs_le.mpr x.property).trans hrρ) hz
  refine ⟨r,ρ,hr,hρ,g,⟨hrHalf,hRect,_,_,T,u,hT,hθ,fun f => ⟨hMono f,hLip f,hG f⟩,hAnchor,hg,hLim⟩,?_,?_⟩
  · intro x hx
    change (p.1+x.val,g.val x)=p
    rw [hx,add_zero,hCenter x hx]
  · intro x
    obtain ⟨b,hb,hStep,hBack⟩ := hBounds.fixed_graph_backward hr hA hE g.property hCenter hF' x
    refine ⟨b,hb,fun n => ?_,?_⟩
    · obtain ⟨h₁,h₂⟩ := hStep n
      apply Prod.ext
      · change (L (p.1+(b (n+1)).val,g.val (b (n+1)))).1=p.1+(b n).val+(j:ℝ)
        linarith only [h₁]
      · simpa only [liftGraphPoint,Prod.snd_add,deckTranslation,Int.cast_zero,Prod.mk_zero_zero,add_zero] using h₂.symm
    · have hC : Continuous (fun q : LiftState => (p.1+q.1,q.2)) :=
        (continuous_const.add continuous_fst).prodMk continuous_snd
      simpa only [Function.comp_def,liftGraphPoint,add_zero,Prod.mk.eta] using hC.continuousAt.tendsto.comp hBack

#print axioms local_forward_arc_bounds_of_lift_blocks
#print axioms LocalForwardArcBounds.forward_inverse_parameter
#print axioms local_unstable_lift_graph_of_blocks

end
end BasinCrisis
