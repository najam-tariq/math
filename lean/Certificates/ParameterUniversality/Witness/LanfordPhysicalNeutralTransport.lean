import Witness.PairCoordinate
import Witness.FlipCoordinateTransport
import Witness.LanfordFlipRectangleData

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

/-- The collar for the analytic branch and the physical trapping
interval need not coincide. Intersect the first with the pullback of
the second; the rescaled neutral point lies strictly inside both. -/
theorem physical_branch_transport {ρ : ℝ} (hρ : 0<ρ)
    {F v b P f : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {a lo hi pStar eps : ℝ}
    (D : AnalyticQuadraticConjugateData F v b Φ)
    (H : PositiveVelocityFlow (v-b) (-a) 1 P Φ)
    (ha : 0 < a) (ha₁ : a < 1) (hFc : Continuous F)
    (hLeft : F (-1)= -a) (hRight : F 1= -a)
    (hMap : MapsTo F (Icc (-1) 1) (Icc (-a) 1))
    (hv : ContDiff ℝ shapeSmoothOrder v)
    (hp : 0<pStar) (hε : 0<eps) (hlo : lo< -(2:ℝ)/5) (hhi : 1<hi)
    (hf : ContDiff ℝ shapeSmoothOrder f)
    (hShape : ∀ x∈Icc lo hi, f (embedding P pStar eps x)=embedding P pStar eps (F x)/pStar)
    (hTrap : ∀ᶠ t in 𝓝 (0:ℝ), MapsTo (Φ t ∘ F) (Icc lo hi) (Icc lo hi)) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      (∀ c d, AppendixAShape f c d → physicalParameter pStar eps t∈Ioo (0:ℝ) 1 →
        embedding P pStar eps (oddQuadraticCoordinate v t 0)=c →
        StrictSlope (oddQuadraticConjugate F v Φ t) (1+ρ) →
        PairBounds (fun z => physicalParameter pStar eps t*f z) c) ∧
      ((∀ k : ℕ, ContinuousAt (fun t => realReturnScale (oddQuadraticConjugate F v Φ t) k) t) ∧
       (∀ j : ℕ, let o := embedding P pStar eps (oddQuadraticCoordinate v t 0)
         ((oddQuadraticConjugate F v Φ t)^[j]) 0<0 ↔
           ((fun x => physicalParameter pStar eps t*f x)^[j]) o<o)) ∧
      (∀ k : ℕ, ∀ y∈uIcc 0 (realReturnScale (oddQuadraticConjugate F v Φ t) k),
        minimalPeriod (oddQuadraticConjugate F v Φ t) y =
        minimalPeriod (fun z => physicalParameter pStar eps t*f z)
          (embedding P pStar eps (oddQuadraticCoordinate v t y))) ∧
      ∀ k : ℕ, ∀ x∈Ioo (-(1:ℝ)/5) 0,
        let y := realReturnScale (oddQuadraticConjugate F v Φ t) k*x
        let M := fun z => physicalParameter pStar eps t * f z
        let z := embedding P pStar eps (oddQuadraticCoordinate v t y)
        ∀ {μ : ℝ}, minimalPeriod (oddQuadraticConjugate F v Φ t) y=2^(k+1) →
        HasDerivAt ((oddQuadraticConjugate F v Φ t)^[2^(k+1)]) μ y →
        minimalPeriod M z=2^(k+1) ∧ HasDerivAt (M^[2^(k+1)]) μ z ∧
          let o := embedding P pStar eps (oddQuadraticCoordinate v t 0)
          (z-o)*((M^[2^k]) o-o)<0 := by
  obtain ⟨O,hOpen,hIn,hAna,hConj⟩ := D.open_chart
  obtain ⟨A,B,hA,hB,h0,hOld,hAB⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hOpen hIn
  obtain ⟨δ,hδ,hδB⟩ := exists_Icc_collar_subset_open (by norm_num : (-1:ℝ) ≤ 1) hB hOld
  obtain ⟨ε,hCollarSize,hCollarSize1,hCollarTrap⟩ := exists_invariant_old_collar ha ha₁ hFc hLeft hRight hMap
  let e := min (min δ ρ) ε
  have he : 0 < e := lt_min (lt_min hδ hρ) hCollarSize
  have he1 : e < 1 := (min_le_right (min δ ρ) ε).trans_lt hCollarSize1
  let K := Icc (-1-e) (1+e)
  let G := oddQuadraticConjugate F v Φ
  have hKB : K ⊆ B := by
    intro x hx
    apply hδB
    have hed : e ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨by linarith only [hx.1,hed],by linarith only [hx.2,hed]⟩
  have hA0 : (0:ℝ)∈A := h0 (mem_singleton _)
  have hAt0 (x : ℝ) (hx : x∈K) : G 0 x=F x := by
    have heq := hConj (0,x) (hAB (show (0,x)∈A ×ˢ B from ⟨hA0,hKB hx⟩))
    simpa only [oddQuadraticCoordinate_zero,H.zero_time,G] using heq
  have hZ : MapsTo (G 0) K (Ioo (-1-e) (1+e)) := by
    intro x hx
    rw [hAt0 x hx]
    exact hCollarTrap e he (min_le_right _ _) hx
  have hCont (x : ℝ) (hx : x∈K) : ContinuousAt (fun z : ℝ×ℝ => G z.1 z.2) (0,x) :=
    (hAna (0,x) (hAB (show (0,x)∈A ×ˢ B from ⟨hA0,hKB hx⟩))).continuousAt

  have hStay := eventually_mapsTo_Icc_of_at_zero hCont hZ


  have hContCoord (z : ℝ) : Continuous (fun t => oddQuadraticCoordinate v t z) := by
    unfold oddQuadraticCoordinate
    fun_prop
  have hNearL : ∀ᶠ t in 𝓝 (0:ℝ), lo<oddQuadraticCoordinate v t (-2/5) :=
    ((hContCoord (-2/5)).continuousAt (x:=0)).tendsto.eventually (Ioi_mem_nhds (by simpa using hlo))
  have hNearR : ∀ᶠ t in 𝓝 (0:ℝ), oddQuadraticCoordinate v t (2/5)<hi :=
    ((hContCoord (2/5)).continuousAt (x:=0)).tendsto.eventually (Iio_mem_nhds (by
      simpa using (show (2:ℝ)/5<hi by linarith)))
  have hK2 : K ⊆ Icc (-2:ℝ) 2 := fun z hz =>
    ⟨by linarith only [hz.1,he1],by linarith only [hz.2,he1]⟩
  filter_upwards [hA.mem_nhds hA0,hStay,oddQuadraticCoordinate_eventually_strictMonoOn hv,
    odd_chart_eventually_regular hv,hTrap,hNearL,hNearR] with t ht hg hMon hPos hT hL hR
  let h := oddQuadraticCoordinate v t
  let E := embedding P pStar eps
  let J := K ∩ h ⁻¹' Icc lo hi
  let m := physicalParameter pStar eps t
  let M := fun z => m*f z
  have h0K : (0:ℝ)∈K := ⟨by linarith only [he],by linarith only [he]⟩
  have heq (z : ℝ) (hz : z∈J) : h (G t z)=Φ t (F (h z)) :=
    hConj (t,z) (hAB (show (t,z)∈A ×ˢ B from ⟨ht,hKB hz.1⟩))
  have hJ : MapsTo (G t) J J := by
    intro z hz
    refine ⟨hg hz.1,?_⟩
    change h (G t z)∈Icc lo hi
    rw [heq z hz]
    exact hT hz.2
  have hInj : InjOn (E ∘ h) J := by
    intro z hz w hw hew
    exact hMon.injOn (hK2 hz.1) (hK2 hw.1)
      ((embedding_strictMono P H.primitive_mono hp hε).injective hew)
  have hM : 0 < m := mul_pos hp (Real.exp_pos _)
  have hTime : eps*Real.log (m/pStar)=t := by
    rw [show m/pStar=Real.exp (t/eps) by dsimp [m,physicalParameter]; field_simp [hp.ne'],Real.log_exp]
    field_simp [hε.ne']
  have hE (z : ℝ) (hz : z∈J) : (E ∘ h) (G t z)=M ((E ∘ h) z) := by
    have hm := H.realizes_multiplier F f hp hε.ne' hM (hShape (h z) hz.2)
    rw [hTime] at hm
    change E (h (G t z))=M (E (h z))
    rw [heq z hz]
    exact hm
  have h0J : (0:ℝ)∈J := by
    have hh : h 0∈Icc lo hi := by
      have hLe : oddQuadraticCoordinate v t (-2/5) ≤ h 0 :=
        hMon.monotoneOn (by norm_num) (by norm_num) (by norm_num)
      have hGe : h 0 ≤ oddQuadraticCoordinate v t (2/5) :=
        hMon.monotoneOn (by norm_num) (by norm_num) (by norm_num)
      exact ⟨hL.le.trans hLe,hGe.trans hR.le⟩
    exact ⟨h0K,hh⟩
  have hIter (n : ℕ) : ContinuousAt (fun r => ((G r)^[n]) 0) t := by
    induction n with
    | zero => exact continuousAt_const
    | succ n ih =>
      have hIn := hAB (show (t,((G t)^[n]) 0)∈A ×ˢ B from ⟨ht,hKB (hg.iterate n h0K)⟩)
      have hC : ContinuousAt (fun w : ℝ×ℝ => G w.1 w.2) (t,((G t)^[n]) 0) :=
        (hAna _ hIn).continuousAt
      simp only [iterate_succ_apply']
      exact hC.comp (f:=fun r => (r,((G r)^[n]) 0)) (continuousAt_id.prodMk ih)
  let θ := E ∘ h
  have hcon (i : ℕ) : θ (((G t)^[i]) 0)=(M^[i]) (θ 0) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply',iterate_succ_apply',←ih]; exact hE _ (hJ.iterate i h0J)
  have hmono : StrictMonoOn θ K := fun _ hu _ hv huv =>
    embedding_strictMono P H.primitive_mono hp hε (hMon (hK2 hu) (hK2 hv) huv)
  have hJord : OrdConnected J := by
    constructor
    intro x hx y hy z hz
    have hzK : z∈K := ⟨hx.1.1.trans hz.1,hz.2.trans hy.1.2⟩
    exact ⟨hzK,⟨hx.2.1.trans (hMon.monotoneOn (hK2 hx.1) (hK2 hzK) hz.1),
      (hMon.monotoneOn (hK2 hzK) (hK2 hy.1) hz.2).trans hy.2.2⟩⟩
  refine ⟨?_,⟨fun k => hIter (2^k),?_⟩,?_,?_⟩
  · intro c d hshape hpar hθ0 hsl
    refine no_full_contact_of_conjugacy (θ:=θ) hshape hpar hsl h0J hθ0 hJord hJ
      (hmono.mono inter_subset_left) ?_ ?_ hE
    · intro y hy
      obtain ⟨d,hd,hdh⟩ := hPos y (hK2 hy.1)
      have hDer : HasDerivAt E (E (h y)*(deriv P (h y)/eps)) (h y) :=
        embedding_hasDerivAt (H.primitive_smooth.differentiable (by simp [shapeSmoothOrder]) _)
      exact ⟨_,(mul_pos (mul_pos (embedding_positive P hp _ _)
        (div_pos (H.primitive_deriv_pos _) hε)) hd).ne',hDer.comp y hdh⟩
    · intro y hy
      have heρ : e≤ρ := (min_le_left _ _).trans (min_le_right _ _)
      have hAn := hAna _ (hAB (show (t,y)∈A ×ˢ B from ⟨ht,hKB hy.1⟩))
      exact ⟨abs_le.mpr ⟨by linarith only [hy.1.1,heρ],by linarith only [hy.1.2,heρ]⟩,
        (analytic_slice (G:=G) hAn).differentiableAt⟩
  · intro j
    change ((G t)^[j]) 0<0 ↔ (M^[j]) (θ 0)<θ 0
    rw [←hcon]
    exact (hmono.lt_iff_lt (hg.iterate j h0K) h0K).symm
  · intro k y hy
    have hyJ : y∈J := hJord.uIcc_subset h0J (hJ.iterate (2^k) h0J) hy
    have hCon (n : ℕ) : (E ∘ h) (((G t)^[n]) y)=(M^[n]) ((E ∘ h) y) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',hE _ (hJ.iterate n hyJ),ih]
    apply minimalPeriod_eq_minimalPeriod_iff.mpr
    intro n
    change ((G t)^[n]) y=y ↔ (M^[n]) ((E ∘ h) y)=(E ∘ h) y
    rw [←hCon]
    exact ⟨fun e => congrArg (E ∘ h) e,fun e => hInj (hJ.iterate n hyJ) hyJ e⟩
  intro k x hx
  let y := realReturnScale (G t) k*x
  have hs : |realReturnScale (G t) k|≤2 := abs_le.mpr (hK2 (hg.iterate (2^k) h0K))
  have hx' : |x|<1/5 := by
    rw [abs_lt]
    constructor <;> linarith only [hx.1,hx.2]
  have hy : |y|<2/5 := by
    rw [show y=realReturnScale (G t) k*x from rfl,abs_mul]
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg x)).trans_lt (by linarith only [hx'])
  have hyK : y∈Ioo (-1-e) (1+e) := by
    obtain ⟨hl,hr⟩ := abs_lt.mp hy
    constructor <;> linarith only [hl,hr,he]
  have hy2 := hK2 (Ioo_subset_Icc_self hyK)
  have hey : h y∈Ioo lo hi := by
    obtain ⟨hl,hr⟩ := abs_lt.mp hy
    exact ⟨hL.trans (hMon (by norm_num) hy2 (by linarith only [hl])),
      (hMon hy2 (by norm_num) hr).trans hR⟩
  obtain ⟨d,hd,hdh⟩ := hPos y hy2
  have hyJ : J∈𝓝 y := inter_mem (Icc_mem_nhds hyK.1 hyK.2)
    (hdh.continuousAt.preimage_mem_nhds (Icc_mem_nhds hey.1 hey.2))
  have hDer : HasDerivAt E (E (h y)*(deriv P (h y)/eps)) (h y) :=
    embedding_hasDerivAt (H.primitive_smooth.differentiable (by simp [shapeSmoothOrder]) _)
  have hNZ : E (h y)*(deriv P (h y)/eps)*d≠0 :=
    (mul_pos (mul_pos (embedding_positive P hp _ _) (div_pos (H.primitive_deriv_pos _) hε)) hd).ne'
  have hDiff : Differentiable ℝ M := (hf.differentiable (by simp [shapeSmoothOrder])).const_mul m
  intro _ _ _ μ hPer hMul
  have hP := neutral_transport (E:=E ∘ h) (x:=y) hyJ hJ hInj hE (hDer.comp y hdh) hNZ hDiff hPer hMul
  refine ⟨hP.1,hP.2,?_⟩
  let w := realReturnScale (G t) k
  have hw : w∈K := hg.iterate (2^k) h0K
  have hxneg : x<0 := hx.2
  have hwne : w≠0 := by
    intro hz
    have hp0 : IsPeriodicPt (G t) (2^k) 0 := hz
    have hy0 : y=0 := by change w*x=0; rw [hz,zero_mul]
    change minimalPeriod (G t) y=2^(k+1) at hPer
    rw [hy0] at hPer
    have hl := hp0.minimalPeriod_le (by positivity)
    rw [hPer,pow_succ] at hl
    have hk : 0<(2:ℕ)^k := by positivity
    omega
  change (θ y-θ 0)*((M^[2^k]) (θ 0)-θ 0)<0
  rw [←hcon]
  rcases hwne.lt_or_gt with hlt|hlt
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr (hmono h0K (mem_of_mem_nhds hyJ).1
      (mul_pos_of_neg_of_neg hlt hxneg))) (sub_neg.mpr (hmono hw h0K hlt))
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr (hmono (mem_of_mem_nhds hyJ).1 h0K
      (mul_neg_of_pos_of_neg hlt hxneg))) (sub_pos.mpr (hmono h0K hw hlt))

theorem physical_neutral_transport
    {F v b P f : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {a lo hi pStar eps : ℝ}
    (D : AnalyticQuadraticConjugateData F v b Φ)
    (H : PositiveVelocityFlow (v-b) (-a) 1 P Φ)
    (ha : 0 < a) (ha₁ : a < 1) (hFc : Continuous F)
    (hLeft : F (-1)= -a) (hRight : F 1= -a)
    (hMap : MapsTo F (Icc (-1) 1) (Icc (-a) 1))
    (hv : ContDiff ℝ shapeSmoothOrder v)
    (hp : 0<pStar) (hε : 0<eps) (hlo : lo< -(2:ℝ)/5) (hhi : 1<hi)
    (hf : ContDiff ℝ shapeSmoothOrder f)
    (hShape : ∀ x∈Icc lo hi, f (embedding P pStar eps x)=embedding P pStar eps (F x)/pStar)
    (hTrap : ∀ᶠ t in 𝓝 (0:ℝ), MapsTo (Φ t ∘ F) (Icc lo hi) (Icc lo hi)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ k : ℕ, ∀ x∈Ioo (commonLeft:ℝ) (commonRight:ℝ),
      let y := realReturnScale (oddQuadraticConjugate F v Φ t) k*x
      let M := fun z => physicalParameter pStar eps t * f z
      minimalPeriod (oddQuadraticConjugate F v Φ t) y=2^(k+1) →
      HasDerivAt ((oddQuadraticConjugate F v Φ t)^[2^(k+1)]) (-1) y →
      ∃ z, minimalPeriod M z=2^(k+1) ∧ HasDerivAt (M^[2^(k+1)]) (-1) z := by
  filter_upwards [physical_branch_transport zero_lt_one D H ha ha₁ hFc hLeft hRight hMap hv hp hε hlo hhi hf
    hShape hTrap] with t ht k x hx
  intro y M hPer hMul
  have hx' : x∈Ioo (-(1:ℝ)/5) 0 :=
    ⟨(by norm_num [commonLeft] : -(1:ℝ)/5<(commonLeft:ℝ)).trans hx.1,
      hx.2.trans (by norm_num [commonRight])⟩
  have hP := ht.2.2.2 k x hx' hPer hMul
  exact ⟨embedding P pStar eps (oddQuadraticCoordinate v t y),hP.1,hP.2.1⟩

#print axioms physical_branch_transport
#print axioms physical_neutral_transport
end
end FeigenbaumTangency.LanfordFlipBox
