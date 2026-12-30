import NT.DynamicalSystems.BasinCrisis.EnlargedUpperCone
import NT.DynamicalSystems.BasinCrisis.LiftedStableGraph

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology ENNReal NNReal BasinCrisis

noncomputable section

/-- The unit cone and the two block bounds also preserve a cone
of slope two, with expansion at least Λ-A. -/
theorem LiftedConeOperator.widen {D : LiftOperator} {Λ A B : ℝ}
    (h : LiftedConeOperator D Λ A B) (hA : 0≤A) (hB : 0≤B) (hRoom : 2*(A+B)≤Λ)
    (v : CenterVector) (hv : ‖v‖≤2) :
    Λ-A≤(D (1,v)).1 ∧ ‖(D (1,v)).2‖≤2*(D (1,v)).1 := by
  let w : CenterVector := (1/2:ℝ) • v
  have hw : ‖w‖≤1 := by
    rw [show ‖w‖=(1/2:ℝ)*‖v‖ by simp [w,norm_smul]]
    linarith only [hv]
  have hww : w+w=v := by
    rw [←two_smul ℝ w]
    dsimp [w]
    rw [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]
  have he : D (1,v)=D (1,w)+D (0,w) := by
    rw [←D.map_add,Prod.mk_add_mk,add_zero,hww]
  have hAw := (h.2 w).1.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hw hA)
  have hBw := (h.2 w).2.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hw hB)
  have hA₀ : -A≤(D (0,w)).1 := (abs_le.mp hAw).1
  have h0 := h.1 w hw
  rw [he,Prod.fst_add,Prod.snd_add]
  refine ⟨by linarith only [h0.1,hA₀],(norm_add_le _ _).trans ?_⟩
  linarith only [h0.1,h0.2,hA₀,hBw,hRoom,hB]

theorem wide_positive_secants {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L)
    {S : Set LiftState} (hS : Convex ℝ S) {Λ A B H : ℝ}
    (D : HorizontalConeJetBounds L S Λ A B H) (hRoom : 2*(A+B)≤Λ) (hExpand : 1<Λ-A)
    (p q : LiftState) (hp : ∀ n, (L^[n]) p∈S) (hq : ∀ n, (L^[n]) q∈S)
    (hxy : 0<q.1-p.1) (hCone : ‖q.2-p.2‖≤2*(q.1-p.1)) :
    ∀ n : ℕ, (Λ-A)^n*(q.1-p.1)≤liftOrbitWidth L p q n ∧
      ‖(liftOrbitGap L p q n).2‖≤2*liftOrbitWidth L p q n := by
  have hE : 0<Λ-A := zero_lt_one.trans hExpand
  intro n
  induction n with
  | zero => exact ⟨by simpa only [pow_zero,one_mul] using le_rfl,hCone⟩
  | succ n ih =>
    let d := liftOrbitGap L p q n
    let J := orbitSecantJet L p q n
    have hd : 0<d.1 := (mul_pos (pow_pos hE _) hxy).trans_le ih.1
    let u := normalizedSecant d
    have hu : ‖u‖≤2 := by
      change ‖d.1⁻¹ • d.2‖≤2
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),←div_eq_inv_mul]
      exact (div_le_iff₀ hd).mpr ih.2
    have hJ : LiftedConeOperator J Λ A B :=
      (averagedLiftDerivative_cone hL hS D (hp n) (hq n)).1
    have hStep := hJ.widen D.horizontalCross_nonneg D.centerBlock_nonneg hRoom u hu
    have hRec : liftOrbitGap L p q (n+1)=d.1 • J (1,u) := by
      rw [←orbitSecantJet_action hL]
      change J d=d.1 • J (1,u)
      rw [←J.map_smul,normalizedSecant_recovers hd.ne']
    change _≤(liftOrbitGap L p q (n+1)).1 ∧
      ‖(liftOrbitGap L p q (n+1)).2‖≤2*(liftOrbitGap L p q (n+1)).1
    rw [hRec]
    change (Λ-A)^(n+1)*(q.1-p.1)≤d.1*(J (1,u)).1 ∧
      ‖d.1 • (J (1,u)).2‖≤2*(d.1*(J (1,u)).1)
    refine ⟨?_,?_⟩
    · rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih.1 hE.le).trans (by
        rw [mul_comm (Λ-A)]
        exact mul_le_mul_of_nonneg_left hStep.1 hd.le)
    · rw [norm_smul,Real.norm_of_nonneg hd.le]
      exact (mul_le_mul_of_nonneg_left hStep.2 hd.le).trans_eq (by ring)

theorem co_tracking_horizontal_slope {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L)
    {S : Set LiftState} (hS : Convex ℝ S) {Λ A B H : ℝ}
    (D : HorizontalConeJetBounds L S Λ A B H) (hRoom : 2*(A+B)≤Λ) (hExpand : 1<Λ-A)
    (p q : LiftState) (hp : ∀ n, (L^[n]) p∈S) (hq : ∀ n, (L^[n]) q∈S)
    (hTrack : Tendsto (fun n : ℕ => dist ((L^[n]) q) ((L^[n]) p)) atTop (𝓝 0)) :
    |q.1-p.1|≤(1/2)*‖q.2-p.2‖ := by
  have hEx (p q : LiftState) (hp : ∀ n, (L^[n]) p∈S) (hq : ∀ n, (L^[n]) q∈S)
      (hOrd : 0<q.1-p.1) (hCone : ‖q.2-p.2‖≤2*(q.1-p.1))
      (hT : Tendsto (fun n : ℕ => dist ((L^[n]) q) ((L^[n]) p)) atTop (𝓝 0)) : False := by
    have hB := wide_positive_secants hL hS D hRoom hExpand p q hp hq hOrd hCone
    have hInf := (tendsto_pow_atTop_atTop_of_one_lt hExpand).atTop_mul_const hOrd
    obtain ⟨n,hLarge,hSmall⟩ := ((hInf.eventually_ge_atTop 1).and
      (hT.eventually (gt_mem_nhds zero_lt_one))).exists
    have hh := (show liftOrbitWidth L p q n ≤ dist ((L^[n]) q) ((L^[n]) p) from by
      rw [dist_eq_norm]
      have hh := norm_fst_le ((L^[n]) q-(L^[n]) p)
      rw [Real.norm_eq_abs] at hh
      exact (le_abs_self _).trans hh)
    exact hSmall.not_ge ((hLarge.trans (hB n).1).trans hh)
  by_contra! hf
  rcases lt_trichotomy p.1 q.1 with h|h|h
  · rw [abs_of_pos (sub_pos.mpr h)] at hf
    exact hEx p q hp hq (sub_pos.mpr h) (by linarith only [hf]) hTrack
  · rw [h,sub_self,abs_zero] at hf
    exact (mul_nonneg (by norm_num : 0≤(1/2:ℝ)) (norm_nonneg _)).not_gt hf
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h),norm_sub_rev] at hf
    exact hEx q p hq hp (sub_pos.mpr h) (by linarith only [hf])
      (hTrack.congr (fun _ => dist_comm _ _))

/-- A narrow stable graph across the center ball intersects a nearby
unit-slope graph in the interior of its horizontal crop. -/
theorem half_slope_graph_intersects_cone {Z : Type*} [NormedAddCommGroup Z]
    {x₀ a : ℝ} {z₀ : Z} (ha : 0<a) (v : ℝ→Z) (f : Z→ℝ)
    (hv : LipschitzOnWith 1 v (Icc (x₀-a) (x₀+a)))
    (hf : LipschitzOnWith (1/2) f (Metric.closedBall z₀ (2*a)))
    (hAnchor : f z₀=x₀) (hNear : ‖v x₀-z₀‖≤a/2) :
    ∃ x∈Ioo (x₀-a) (x₀+a), f (v x)=x ∧ ‖v x-z₀‖≤3*a/2 := by
  let I := Icc (x₀-a) (x₀+a)
  have hlr : x₀-a≤x₀+a := by linarith only [ha]
  have h₀ : x₀∈I := ⟨by linarith only [ha],by linarith only [ha]⟩
  have hl : x₀-a∈I := ⟨le_rfl,hlr⟩
  have hr : x₀+a∈I := ⟨hlr,le_rfl⟩
  have hCenter (x : ℝ) (hx : x∈I) : ‖v x-z₀‖≤3*a/2 := by
    have hL := hv.dist_le_mul x hx x₀ h₀
    rw [dist_eq_norm,Real.dist_eq,NNReal.coe_one,one_mul] at hL
    have hx₀ : |x-x₀|≤a := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have hTri : ‖v x-z₀‖≤‖v x-v x₀‖+‖v x₀-z₀‖ := by
      rw [show v x-z₀=(v x-v x₀)+(v x₀-z₀) by abel]
      exact norm_add_le _ _
    linarith only [hTri,hL,hx₀,hNear]
  have hMap : MapsTo v I (Metric.closedBall z₀ (2*a)) :=
    fun x hx => Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hCenter x hx).trans (by linarith only [ha]))
  have hz : z₀∈Metric.closedBall z₀ (2*a) := Metric.mem_closedBall_self (by positivity)
  have hBound (x : ℝ) (hx : x∈I) : |f (v x)-x₀|≤3*a/4 := by
    have h := hf.dist_le_mul (v x) (hMap hx) z₀ hz
    rw [Real.dist_eq,hAnchor,dist_eq_norm,show ((1/2:ℝ≥0):ℝ)=1/2 by norm_num] at h
    linarith only [h,hCenter x hx]
  let G (x : ℝ) := x-f (v x)
  have hG : ContinuousOn G I := continuous_id.continuousOn.sub (hf.continuousOn.comp hv.continuousOn hMap)
  have hL : G (x₀-a)<0 := by dsimp [G]; linarith only [(abs_le.mp (hBound _ hl)).1,ha]
  have hR : 0<G (x₀+a) := by dsimp [G]; linarith only [(abs_le.mp (hBound _ hr)).2,ha]
  obtain ⟨x,hx,hEq⟩ := intermediate_value_Icc hlr hG ⟨hL.le,hR.le⟩
  have hxi : x∈Ioo (x₀-a) (x₀+a) :=
    ⟨lt_of_le_of_ne hx.1 (fun h => hL.ne (h ▸ hEq)),
      lt_of_le_of_ne hx.2 (fun h => hR.ne' (h ▸ hEq))⟩
  exact ⟨x,hxi,(sub_eq_zero.mp hEq).symm,hCenter x hx⟩

/-- A stable graph through a point hits any sufficiently close unit-slope
transversal, with the same exponential tracking and target membership. -/
theorem HasLiftedStableGraphAt.intersects_nearby_cone
    {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L) {S : Set LiftState} (hS : Convex ℝ S)
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L S Λ A B H)
    (hRoom : 2*(A+B)≤Λ) (hExpand : 1<Λ-A)
    {p : LiftState} {kappa R b a : ℝ} {E : Set LiftState}
    (h : HasLiftedStableGraphAt L p kappa R b E) (hκ : 0<kappa) (hb : 1≤b)
    (ha : 0<a) (hRad : b*(2*a)≤R)
    (hTube : ∀ n y, ‖y-(L^[n]) p‖≤4*b*a → y∈S)
    (v : ℝ→CenterVector) (hv : LipschitzOnWith 1 v (Icc (p.1-a) (p.1+a)))
    (hNear : ‖v p.1-p.2‖≤a/2) :
    ∃ x∈Ioo (p.1-a) (p.1+a), (x,v x)∈E ∧
      ∀ n, ‖(L^[n]) (x,v x)-(L^[n]) p‖≤(4*b*a)*exp (-kappa*(n:ℝ)) := by
  obtain ⟨J,N,hJ,hN,g,hg₀,hgLip,hQuad,hTarget,hTrack⟩ := h
  let K := Metric.closedBall p.2 (2*a)
  have hSmall (z : CenterVector) (hz : z∈K) : N (z-p.2)≤R :=
    ((hN (z-p.2)).2.trans (mul_le_mul_of_nonneg_left
      (by simpa only [K,Metric.mem_closedBall,dist_eq_norm] using hz) (zero_le_one.trans hb))).trans hRad
  let point (z : CenterVector) (hz : z∈K) : LiftState :=
    p+J (g ⟨z-p.2,hSmall z hz⟩,z-p.2)
  have hPoint (z : CenterVector) (hz : z∈K) : (point z hz).2=z := by
    change p.2+(J _).2=z
    rw [hJ,add_sub_cancel]
  have hBnd (z : CenterVector) (hz : z∈K) (n : ℕ) :
      ‖(L^[n]) (point z hz)-(L^[n]) p‖≤(4*b*a)*exp (-kappa*(n:ℝ)) := by
    apply (hTrack ⟨z-p.2,hSmall z hz⟩ n).trans
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have hh := (hN (z-p.2)).2.trans (mul_le_mul_of_nonneg_left
      (by simpa only [K,Metric.mem_closedBall,dist_eq_norm] using hz) (zero_le_one.trans hb))
    linarith only [hh]
  have hMem (z : CenterVector) (hz : z∈K) (n : ℕ) : (L^[n]) (point z hz)∈S := by
    apply hTube
    apply (hBnd z hz n).trans
    have he : exp (-kappa*(n:ℝ))≤1 := exp_le_one_iff.mpr (by
      rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hκ.le (Nat.cast_nonneg n)))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he (by positivity : 0≤4*b*a)
  have hClose (z : CenterVector) (hz : z∈K) :
      Tendsto (fun n : ℕ => dist ((L^[n]) (point z hz)) ((L^[n]) p)) atTop (𝓝 0) := by
    have hExp : Tendsto (fun n : ℕ => exp (-kappa*(n:ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos hκ).mpr tendsto_natCast_atTop_atTop)
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => by simpa only [dist_eq_norm] using hBnd z hz n)
      (by simpa only [mul_zero] using hExp.const_mul (4*b*a))
  classical
  let f (z : CenterVector) : ℝ := if hz : z∈K then (point z hz).1 else p.1
  have hf : LipschitzOnWith (1/2) f K := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz z' hz'
    have ht : Tendsto (fun n : ℕ => dist ((L^[n]) (point z hz)) ((L^[n]) (point z' hz'))) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg)
        (fun n => (dist_triangle _ ((L^[n]) p) _).trans_eq (by rw [dist_comm ((L^[n]) p)]))
        (by simpa only [add_zero] using (hClose z hz).add (hClose z' hz'))
    have hSlo := co_tracking_horizontal_slope hL hS D hRoom hExpand (point z' hz') (point z hz)
      (hMem z' hz') (hMem z hz) ht
    rw [hPoint z hz,hPoint z' hz'] at hSlo
    rw [show ((1/2:ℝ≥0):ℝ)=1/2 by norm_num,Real.dist_eq,dist_eq_norm]
    simpa only [f,dif_pos hz,dif_pos hz'] using hSlo
  have hz₀ : p.2∈K := Metric.mem_closedBall_self (by positivity)
  have hAt : f p.2=p.1 := by
    rw [show f p.2=(point p.2 hz₀).1 by simp only [f,dif_pos hz₀]]
    have hZero : g ⟨p.2-p.2,hSmall p.2 hz₀⟩=0 := hg₀ _ (sub_self _)
    change p.1+(J (g ⟨p.2-p.2,hSmall p.2 hz₀⟩,p.2-p.2)).1=p.1
    rw [hZero,sub_self,show ((0:ℝ),(0:CenterVector))=(0:LiftState) by rfl,J.map_zero]
    exact add_zero _
  obtain ⟨x,hx,hEq,hz⟩ := half_slope_graph_intersects_cone ha v f hv hf hAt hNear
  have hxK : v x∈K := Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hz.trans (by linarith only [ha]))
  have he : point (v x) hxK=(x,v x) :=
    Prod.ext ((dif_pos hxK).symm.trans hEq) (hPoint _ hxK)
  refine ⟨x,hx,?_,?_⟩
  · rw [←he]
    exact hTarget _
  · rw [←he]
    exact hBnd _ hxK

#print axioms LiftedConeOperator.widen
#print axioms wide_positive_secants
#print axioms co_tracking_horizontal_slope
#print axioms half_slope_graph_intersects_cone
#print axioms HasLiftedStableGraphAt.intersects_nearby_cone

end
end BasinCrisis
