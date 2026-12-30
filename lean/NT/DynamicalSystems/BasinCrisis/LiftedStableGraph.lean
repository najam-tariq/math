import NT.DynamicalSystems.BasinCrisis.MixedOrbitBox

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology BoundedContinuousFunction BasinCrisis

noncomputable section

/-- The initial conditions are a Lipschitz graph through the
base point, expressed in its actual split coordinates. Every
point on the graph shadows the base lifted orbit exponentially. -/
def HasLiftedStableGraphAt (L : LiftState→LiftState) (p : LiftState) (kappa r B : ℝ)
    (target : Set LiftState := univ) : Prop :=
  ∃ (J : LiftState ≃L[ℝ] LiftState) (N : Seminorm ℝ CenterVector),
    (∀ z, (J z).2=z.2) ∧ (∀ v, ‖v‖ ≤ N v ∧ N v ≤ B*‖v‖) ∧
    ∃ g : {s : CenterVector // N s ≤ r}→ℝ,
      (∀ s, s.val=0 → g s=0) ∧
      (∀ s t, ‖g s-g t‖ ≤ N (s.val-t.val)) ∧
      (∃ Q : ℝ, 0 ≤ Q ∧ ∀ s, ‖g s‖ ≤ Q*(N s.val)^2) ∧
      (∀ s, p+J (g s,s.val)∈target) ∧
      ∀ s (j : ℕ), ‖(L^[j]) (p+J (g s,s.val))-(L^[j]) p‖ ≤ 2*N s.val*exp (-kappa*(j:ℝ))

def HasLiftedStableGraph (L : LiftState→LiftState) (p : LiftState) (kappa : ℝ) : Prop :=
  ∃ r B : ℝ, 0 < r ∧ 1 ≤ B ∧ HasLiftedStableGraphAt L p kappa r B

private theorem bounded_expanding_scalar (x a e : ℕ→ℝ) {Λ r E : ℝ}
    (hΛ : 1 < Λ) (hA : ∀ j, Λ ≤ a j) (hX : ∀ j, ‖x j‖ ≤ r)
    (hE : ∀ j, ‖e j‖ ≤ E) (hRec : ∀ j, x (j+1)=a j*x j+e j) :
    ∀ j, ‖x j‖ ≤ E/(Λ-1) := by
  let M := ⨆ j, ‖x j‖
  have hM (j : ℕ) : ‖x j‖ ≤ M := le_ciSup (f:=fun i => ‖x i‖)
    ⟨r,forall_mem_range.mpr hX⟩ j
  have hMd : M ≤ (M+E)/Λ := ciSup_le fun j => by
    have hA₀ : 0 ≤ a j := (zero_lt_one.trans hΛ).le.trans (hA j)
    have hs : a j*x j = x (j+1)-e j := by rw [hRec,add_sub_cancel_right]
    have hn := norm_sub_le (x (j+1)) (e j)
    rw [←hs,norm_mul,Real.norm_of_nonneg hA₀] at hn
    apply (le_div_iff₀ (zero_lt_one.trans hΛ)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (hA j) (norm_nonneg _)).trans
      (hn.trans (add_le_add (hM (j+1)) (hE j)))
  have h := (le_div_iff₀ (zero_lt_one.trans hΛ)).mp hMd
  have hm : M ≤ E/(Λ-1) := (le_div_iff₀ (sub_pos.mpr hΛ)).mpr (by linarith only [h])
  exact fun j => (hM j).trans hm

theorem liftedRescaledStep_unscale {L : LiftState→LiftState} {p : LiftState}
    {A : ℕ→CenterVector→L[ℝ] CenterVector} {Λ : ℝ}
    (S : LiftedOrbitSplitting L p A Λ) (kappa : ℝ) (j : ℕ) (z : LiftState) :
    liftedOrbitDisplacement S kappa (j+1) (liftedRescaledStep S kappa j z)=
      L ((L^[j]) p+liftedOrbitDisplacement S kappa j z)-(L^[j+1]) p := by
  unfold liftedOrbitDisplacement liftedRescaledStep
  rw [map_smul,ContinuousLinearEquiv.apply_symm_apply,smul_smul,←exp_add]
  rw [show -kappa*((j+1:ℕ):ℝ)+kappa*((j+1:ℕ):ℝ)=0 by ring,exp_zero,one_smul]
  rfl

theorem stable_box_radius {Λ kappa beta K : ℝ}
    (hΛ : 1 < Λ) (hκ' : kappa < beta) (hK : 0 ≤ K) :
    ∃ r e : ℝ, 0 < r ∧ r ≤ 1/2 ∧ 0 < e ∧ K*r ≤ e ∧ (1+e)/Λ < 1 ∧ exp (kappa-beta)+e < 1 := by
  let b := exp (kappa-beta)
  have hb : 0 < b := exp_pos _
  have hb' : b < 1 := exp_lt_one_iff.mpr (sub_neg.mpr hκ')
  let e := min ((Λ-1)/2) ((1-b)/2)
  have he : 0 < e := lt_min (half_pos (sub_pos.mpr hΛ)) (half_pos (sub_pos.mpr hb'))
  have e₁ : (1+e)/Λ < 1 := (div_lt_one (zero_lt_one.trans hΛ)).mpr
    (by have hh : e ≤ (Λ-1)/2 := min_le_left _ _; linarith only [hh,hΛ])
  have e₂ : b+e < 1 := by have hh : e ≤ (1-b)/2 := min_le_right _ _; linarith only [hh,hb']
  let r := min (1/2) (e/(K+1))
  have hDen : 0 < K+1 := by positivity
  have hr : 0 < r := lt_min (by norm_num) (div_pos he hDen)
  have hKr : K*r ≤ e := by
    have hh : r ≤ e/(K+1) := min_le_right _ _
    have hh' := (le_div_iff₀ hDen).mp hh
    nlinarith only [hh',hr]
  exact ⟨r,e,hr,min_le_left _ _,he,hKr,e₁,e₂⟩

set_option maxHeartbeats 1500000 in
theorem lifted_stable_graph_at_of_splitting
    {L : LiftState→LiftState} {p : LiftState}
    {A : ℕ→CenterVector→L[ℝ] CenterVector} {Λ : ℝ} (hΛ : 1 < Λ)
    (S : LiftedOrbitSplitting L p A Λ)
    (N : ℕ→Seminorm ℝ CenterVector) {C delay kappa beta K r e : ℝ}
    (hDelay : 0 ≤ delay) (hκ : delay ≤ kappa)
    (hr : 0 < r) (hr' : r ≤ 1/2) (he : 0 ≤ e) (hKr : K*r ≤ e)
    (e₁ : (1+e)/Λ < 1) (e₂ : exp (kappa-beta)+e < 1) (hK : 0 ≤ K)
    (hN : ∀ j v, ‖v‖ ≤ N j v ∧ N j v ≤ C*exp (delay*(j:ℝ))*‖v‖)
    (hStable : ∀ j v, N (j+1) (A j v) ≤ exp (-beta)*N j v)
    (hErr : ∀ (s : ℝ), 0 ≤ s → s ≤ 1/2 → ∀ j : ℕ, ∀ u v : LiftState,
      orbitBoxNorm (N j) u ≤ s → orbitBoxNorm (N j) v ≤ s →
      orbitBoxNorm (N (j+1)) (liftedRescaledError S kappa j u-liftedRescaledError S kappa j v)
 ≤ K*s*orbitBoxNorm (N j) (u-v)) :
    HasLiftedStableGraphAt L p kappa r (max 1 C) := by
  let b := exp (kappa-beta)
  have hb : 0 < b := exp_pos _
  let B (j : ℕ) := max 1 (C*exp (delay*(j:ℝ)))
  have hB (j : ℕ) : 1 ≤ B j := le_max_left _ _
  have hNB (j : ℕ) (v : CenterVector) : ‖v‖ ≤ N j v ∧ N j v ≤ B j*‖v‖ :=
    ⟨(hN j v).1,(hN j v).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  let a (j : ℕ) := exp kappa*S.expand j
  let A' (j : ℕ) := exp kappa • A j
  let E := liftedRescaledError S kappa
  have ha (j : ℕ) : Λ ≤ a j := by
    have h : 1 ≤ exp kappa := one_le_exp_iff.mpr (hDelay.trans hκ)
    have hh := mul_le_mul_of_nonneg_right h (zero_le_one.trans (hΛ.le.trans (S.expansion j)))
    rw [one_mul] at hh
    exact (S.expansion j).trans hh
  have hA' (j : ℕ) (v : CenterVector) : N (j+1) (A' j v) ≤ b*N j v := by
    change N (j+1) (exp kappa • A j v) ≤ _
    rw [map_smul_eq_mul,Real.norm_of_nonneg (exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (hStable j v) (exp_pos _).le).trans_eq ?_
    dsimp only [b]
    rw [sub_eq_add_neg,exp_add]
    ring
  have hE (j : ℕ) (u v : LiftState) (hu : orbitBoxNorm (N j) u ≤ r)
      (hv : orbitBoxNorm (N j) v ≤ r) :
      orbitBoxNorm (N (j+1)) (E j u-E j v) ≤ e*orbitBoxNorm (N j) (u-v) :=
    (hErr r hr.le hr' j u v hu hv).trans
      (mul_le_mul_of_nonneg_right hKr ((norm_nonneg _).trans (orbitBoxNorm_compare _ (hB j) (hNB j) _).1))
  obtain ⟨z,hZ0,hZ,hLip⟩ := mixed_orbit_box N B hB hNB a A' E hΛ ha hb.le he hr.le
    e₁ e₂ hA' (liftedRescaledError_zero S kappa) hE
  let g (s : {v : CenterVector // N 0 v ≤ r}) := (z s 0).1
  have huB (v : CenterVector) : ‖v‖ ≤ N 0 v ∧ N 0 v ≤ (max 1 C)*‖v‖ := by
    simpa only [B,Nat.cast_zero,mul_zero,exp_zero,mul_one] using hNB 0 v
  let s0 : {v : CenterVector // N 0 v≤r} := ⟨0,by simpa using hr.le⟩
  have hz0 : z s0=0 := hZ0 _ rfl
  have hSmall (s : {v : CenterVector // N 0 v≤r}) (j : ℕ) :
      orbitBoxNorm (N j) (z s j)≤N 0 s.val := by
    simpa only [hz0,Pi.zero_apply,sub_zero,s0] using hLip s s0 j
  refine ⟨S.coord 0,N 0,S.initial_center,huB,g,?_,?_,?_,(fun _ => mem_univ _),?_⟩
  · intro s hs
    change (z s 0).1=0
    rw [hZ0 s hs]
    rfl
  · intro s t
    exact (le_max_left ‖(z s 0).1-(z t 0).1‖ _).trans (hLip s t 0)
  · refine ⟨K/(Λ-1),div_nonneg hK (sub_nonneg.mpr hΛ.le),fun s => ?_⟩
    let d := N 0 s.val
    have hd : 0≤d := apply_nonneg _ _
    have hE' (j : ℕ) : ‖(E j (z s j)).1‖ ≤ K*d^2 := by
      have hh := hErr d hd (s.property.trans hr') j (z s j) 0 (hSmall s j)
        (by simpa only [orbitBoxNorm,Prod.fst_zero,Prod.snd_zero,norm_zero,map_zero,max_self] using hd)
      rw [liftedRescaledError_zero,sub_zero,sub_zero] at hh
      have hb := hh.trans (mul_le_mul_of_nonneg_left (hSmall s j) (mul_nonneg hK hd))
      have hb' : orbitBoxNorm (N (j+1)) (E j (z s j)) ≤ K*d^2 := by
        simpa only [E,pow_two,mul_assoc] using hb
      exact (le_max_left _ _).trans hb'
    have hx (j : ℕ) : ‖(z s j).1‖ ≤ r := (le_max_left _ _).trans ((hZ s).2 j).1
    have hR (j : ℕ) : (z s (j+1)).1 = a j*(z s j).1+(E j (z s j)).1 :=
      congrArg Prod.fst ((hZ s).2 j).2
    have h0 := bounded_expanding_scalar (fun j => (z s j).1) a
      (fun j => (E j (z s j)).1) hΛ ha hx hE' hR 0
    change ‖g s‖ ≤ (K*d^2)/(Λ-1) at h0
    convert h0 using 1
    dsimp [d]
    ring
  · intro s j
    have hStep (i : ℕ) : z s (i+1)=liftedRescaledStep S kappa i (z s i) := by
      rw [liftedRescaledStep_decompose,((hZ s).2 i).2]
      congr 1
      apply Prod.ext
      · change (exp kappa*S.expand i)*(z s i).1=exp kappa*(S.expand i*(z s i).1)
        rw [mul_assoc]
      · rfl
    have hOrbit (j : ℕ) :
        (L^[j]) (p+S.coord 0 (g s,s.val))=(L^[j]) p+liftedOrbitDisplacement S kappa j (z s j) := by
      induction j with
      | zero =>
        have hPair : (g s,s.val)=z s 0 := Prod.ext rfl (hZ s).1.symm
        simp only [iterate_zero_apply,liftedOrbitDisplacement,hPair,Nat.cast_zero,mul_zero,exp_zero,one_smul]
      | succ j ih =>
        simp only [iterate_succ_apply',ih]
        have hh := liftedRescaledStep_unscale S kappa j (z s j)
        rw [←hStep j,iterate_succ_apply'] at hh
        rw [hh]
        abel
    rw [hOrbit,add_sub_cancel_left,liftedOrbitDisplacement,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    have h := (S.forward_bound j (z s j)).trans (mul_le_mul_of_nonneg_left
      (((orbitBoxNorm_compare _ (hB j) (hNB j) _).1).trans (hSmall s j)) (by norm_num))
    exact (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq (mul_comm _ _)

theorem lifted_stable_graph_of_splitting
    {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L) (hDeck : LiftDeckEquivariant L)
    {p : LiftState} {lo hi : ℝ} (hp : ∀ j : ℕ, ((L^[j]) p).2.2∈Icc lo hi)
    {A : ℕ→CenterVector→L[ℝ] CenterVector} {Λ : ℝ} (hΛ : 1 < Λ)
    (S : LiftedOrbitSplitting L p A Λ)
    (N : ℕ→Seminorm ℝ CenterVector) {C delay kappa beta : ℝ}
    (hDelay : 0 ≤ delay) (hκ : delay ≤ kappa) (hκ' : kappa < beta)
    (hN : ∀ j v, ‖v‖ ≤ N j v ∧ N j v ≤ C*exp (delay*(j:ℝ))*‖v‖)
    (hStable : ∀ j v, N (j+1) (A j v) ≤ exp (-beta)*N j v) :
    HasLiftedStableGraph L p kappa := by
  obtain ⟨K,hK,hErr⟩ := liftedRescaledError_bound hL hDeck hp S N hDelay hκ hN
  obtain ⟨r,e,hr,hr',he,hKr,he₁,he₂⟩ := stable_box_radius hΛ hκ' hK
  exact ⟨r,max 1 C,hr,le_max_left _ _,
    lifted_stable_graph_at_of_splitting hΛ S N hDelay hκ hr hr' he.le hKr he₁ he₂ hK hN hStable hErr⟩

/-- A forward shadowing orbit of the lift shadows the projected
physical orbit, even if it leaves the nominal band. -/
theorem projected_tracking_of_lifted_bound {L : LiftState→LiftState} {F : State→State}
    (hLift : Semiconj liftProjection L F) {p q : LiftState} {C kappa : ℝ} (hκ : 0 < kappa)
    (hBound : ∀ j : ℕ, ‖(L^[j]) q-(L^[j]) p‖ ≤ C*exp (-kappa*(j:ℝ))) :
    Tendsto (fun j : ℕ => dist ((F^[j]) (liftProjection q)) ((F^[j]) (liftProjection p))) atTop (𝓝 0) := by
  have hExp : Tendsto (fun j : ℕ => exp (-kappa*(j:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos hκ).mpr tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) (by simpa only [mul_zero] using hExp.const_mul C)
  rw [←hLift.iterate_right j q,←hLift.iterate_right j p]
  exact (liftProjection_dist_le _ _).trans (by simpa only [dist_eq_norm] using hBound j)

/-- In the chosen lift coordinates the stable graph meets every
nearby horizontal slice at its prescribed center coordinate. The
tracking bound shrinks with that actual displacement. -/
theorem HasLiftedStableGraphAt.horizontal_slice
    {L : LiftState→LiftState} {p : LiftState} {kappa r B : ℝ} {target : Set LiftState}
    (h : HasLiftedStableGraphAt L p kappa r B target) (z : CenterVector)
    (hz : B*‖z-p.2‖≤r) :
    ∃ q∈target, q.2=z ∧
      ∀ j : ℕ, ‖(L^[j]) q-(L^[j]) p‖≤2*(B*‖z-p.2‖)*exp (-kappa*(j:ℝ)) := by
  obtain ⟨J,N,hP,hN,g,_,_,_,hTarget,hTrack⟩ := h
  let s : {s : CenterVector // N s≤r} := ⟨z-p.2,((hN _).2.trans hz)⟩
  refine ⟨p+J (g s,s.val),hTarget s,?_,fun j => ?_⟩
  · change p.2+(J (g s,s.val)).2=z
    rw [hP]
    change p.2+(z-p.2)=z
    abel
  · exact (hTrack s j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hN (z-p.2)).2 (by norm_num)) (exp_pos _).le)

#print axioms liftedRescaledStep_unscale
#print axioms stable_box_radius
#print axioms lifted_stable_graph_at_of_splitting
#print axioms lifted_stable_graph_of_splitting
#print axioms projected_tracking_of_lifted_bound
#print axioms HasLiftedStableGraphAt.horizontal_slice

end
end BasinCrisis
