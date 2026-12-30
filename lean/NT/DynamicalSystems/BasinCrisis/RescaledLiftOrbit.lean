import NT.DynamicalSystems.BasinCrisis.LiftedTaylorRemainder

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology BoundedContinuousFunction BasinCrisis

noncomputable section

def orbitBoxNorm (N : Seminorm ℝ CenterVector) (z : LiftState) : ℝ :=
  max ‖z.1‖ (N z.2)

theorem orbitBoxNorm_compare (N : Seminorm ℝ CenterVector) {C : ℝ} (hC : 1 ≤ C)
    (hN : ∀ v, ‖v‖ ≤ N v ∧ N v ≤ C*‖v‖) (z : LiftState) :
    ‖z‖ ≤ orbitBoxNorm N z ∧ orbitBoxNorm N z ≤ C*‖z‖ := by
  refine ⟨max_le_max le_rfl (hN z.2).1,max_le ?_ ?_⟩
  · have h := mul_le_mul_of_nonneg_right hC (norm_nonneg z)
    rw [one_mul] at h
    exact (norm_fst_le z).trans h
  · exact (hN z.2).2.trans (mul_le_mul_of_nonneg_left (norm_snd_le z) (zero_le_one.trans hC))

def liftedOrbitDisplacement {L : LiftState→LiftState} {p : LiftState}
    {A : ℕ→CenterVector→L[ℝ] CenterVector} {Λ : ℝ}
    (S : LiftedOrbitSplitting L p A Λ) (kappa : ℝ) (j : ℕ) (z : LiftState) : LiftState :=
  exp (-kappa*(j:ℝ)) • S.coord j z

def liftedRescaledStep {L : LiftState→LiftState} {p : LiftState}
    {A : ℕ→CenterVector→L[ℝ] CenterVector} {Λ : ℝ}
    (S : LiftedOrbitSplitting L p A Λ) (kappa : ℝ) (j : ℕ) (z : LiftState) : LiftState :=
  exp (kappa*((j+1:ℕ):ℝ)) • (S.coord (j+1)).symm
    (L ((L^[j]) p+liftedOrbitDisplacement S kappa j z)-(L^[j+1]) p)

def liftedRescaledError {L : LiftState→LiftState} {p : LiftState}
    {A : ℕ→CenterVector→L[ℝ] CenterVector} {Λ : ℝ}
    (S : LiftedOrbitSplitting L p A Λ) (kappa : ℝ) (j : ℕ) (z : LiftState) : LiftState :=
  exp (kappa*((j+1:ℕ):ℝ)) • (S.coord (j+1)).symm
    (liftTaylorRemainder L ((L^[j]) p) (liftedOrbitDisplacement S kappa j z))

@[simp] theorem liftedRescaledError_zero {L : LiftState→LiftState} {p : LiftState}
    {A : ℕ→CenterVector→L[ℝ] CenterVector} {Λ : ℝ}
    (S : LiftedOrbitSplitting L p A Λ) (kappa : ℝ) (j : ℕ) :
    liftedRescaledError S kappa j 0=0 := by
  simp [liftedRescaledError,liftedOrbitDisplacement]

theorem liftedRescaledStep_decompose {L : LiftState→LiftState} {p : LiftState}
    {A : ℕ→CenterVector→L[ℝ] CenterVector} {Λ : ℝ}
    (S : LiftedOrbitSplitting L p A Λ) (kappa : ℝ) (j : ℕ) (z : LiftState) :
    liftedRescaledStep S kappa j z=
      exp kappa • (S.expand j*z.1,A j z.2)+liftedRescaledError S kappa j z := by
  let x := (L^[j]) p
  let d := liftedOrbitDisplacement S kappa j z
  have hNext : (L^[j+1]) p=L x := iterate_succ_apply' L j p
  have hEq : L (x+d)-L x=fderiv ℝ L x d+liftTaylorRemainder L x d := by
    unfold liftTaylorRemainder
    abel
  have hExp : exp (kappa*((j+1:ℕ):ℝ))*exp (-kappa*(j:ℝ))=exp kappa := by
    rw [←exp_add]
    congr 1
    push_cast
    ring
  change exp (kappa*((j+1:ℕ):ℝ)) • (S.coord (j+1)).symm (L (x+d)-(L^[j+1]) p)=_
  rw [hNext,hEq,map_add,smul_add]
  congr 1
  change exp (kappa*((j+1:ℕ):ℝ)) • (S.coord (j+1)).symm
    (fderiv ℝ L x (exp (-kappa*(j:ℝ)) • S.coord j z))=_
  rw [ContinuousLinearMap.map_smul,S.identity,map_smul,ContinuousLinearEquiv.symm_apply_apply,smul_smul,hExp]

def rescaledTaylorConstant (H C kappa delay : ℝ) : ℝ :=
  12*H*max 1 C*exp (kappa+delay)

set_option maxHeartbeats 1400000 in
theorem liftedRescaledError_bound_with {L : LiftState→LiftState}
    {p : LiftState} {lo hi H : ℝ} (hH : 0 ≤ H) (hTaylor : LiftTaylorBoundOn L lo hi H)
    (hp : ∀ j : ℕ, ((L^[j]) p).2.2∈Icc lo hi)
    {A : ℕ→CenterVector→L[ℝ] CenterVector} {Λ : ℝ} (S : LiftedOrbitSplitting L p A Λ)
    (N : ℕ→Seminorm ℝ CenterVector) {C delay kappa : ℝ}
    (hDelay : 0 ≤ delay) (hκ : delay ≤ kappa)
    (hN : ∀ j v, ‖v‖ ≤ N j v ∧ N j v ≤ C*exp (delay*(j:ℝ))*‖v‖) :
    ∀ (r : ℝ), 0 ≤ r → r ≤ 1/2 → ∀ j : ℕ, ∀ u v : LiftState,
      orbitBoxNorm (N j) u ≤ r → orbitBoxNorm (N j) v ≤ r →
      orbitBoxNorm (N (j+1)) (liftedRescaledError S kappa j u-liftedRescaledError S kappa j v)
        ≤ rescaledTaylorConstant H C kappa delay*r*orbitBoxNorm (N j) (u-v) := by
  let c := max 1 C
  have hc : 1 ≤ c := le_max_left _ _
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  intro r hr hr' j u v hu hv
  let i := exp (-kappa*(j:ℝ))
  let o := exp (kappa*((j+1:ℕ):ℝ))
  have hi : 0 < i := exp_pos _
  have ho : 0 < o := exp_pos _
  have hi' : i ≤ 1 := exp_le_one_iff.mpr (by
    have hs := mul_nonneg (hDelay.trans hκ) (Nat.cast_nonneg j)
    linarith only [hs])
  have hScale : o*i=exp kappa := by
    change exp (kappa*((j+1:ℕ):ℝ))*exp (-kappa*(j:ℝ))=_
    rw [←exp_add]
    congr 1
    push_cast
    ring
  have hCompare (j : ℕ) (w : LiftState) :
      ‖w‖ ≤ orbitBoxNorm (N j) w ∧ orbitBoxNorm (N j) w ≤ c*exp (delay*(j:ℝ))*‖w‖ := by
    apply orbitBoxNorm_compare
    · have he : 1 ≤ exp (delay*(j:ℝ)) := one_le_exp_iff.mpr (by positivity)
      exact hc.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he hc₀)
    · intro z
      exact ⟨(hN j z).1,(hN j z).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
          (norm_nonneg z))⟩
  let d (w : LiftState) := liftedOrbitDisplacement S kappa j w
  let s := 2*i*r
  have hS : s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hi' hr
    dsimp [s]
    linarith only [hr',h]
  have hD (w : LiftState) (hw : orbitBoxNorm (N j) w ≤ r) : ‖d w‖ ≤ s := by
    change ‖i • S.coord j w‖ ≤ 2*i*r
    rw [norm_smul,Real.norm_of_nonneg hi.le]
    have h := mul_le_mul_of_nonneg_left ((S.forward_bound j w).trans
      (mul_le_mul_of_nonneg_left ((hCompare j w).1.trans hw) (by norm_num))) hi.le
    linarith only [h]
  have hd : d u-d v=d (u-v) := by
    change i • S.coord j u-i • S.coord j v=i • S.coord j (u-v)
    rw [map_sub,smul_sub]
  have hDis : ‖d u-d v‖ ≤ 2*i*orbitBoxNorm (N j) (u-v) := by
    rw [hd]
    change ‖i • S.coord j (u-v)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hi.le]
    have h := mul_le_mul_of_nonneg_left ((S.forward_bound j (u-v)).trans
      (mul_le_mul_of_nonneg_left (hCompare j (u-v)).1 (by norm_num))) hi.le
    linarith only [h]
  let R (w : LiftState) := liftTaylorRemainder L ((L^[j]) p) (d w)
  let E (w : LiftState) := liftedRescaledError S kappa j w
  let normdiff := orbitBoxNorm (N j) (u-v)
  have hNdiff : 0 ≤ normdiff := (norm_nonneg _).trans (hCompare _ _).1
  have hT : ‖R u-R v‖ ≤ H*s*‖d u-d v‖ := hTaylor _ (hp j) s hS _ _ (hD u hu) (hD v hv)
  have hS₀ : 0 ≤ s := by dsimp [s]; positivity
  have hErrEq : E u-E v=o • (S.coord (j+1)).symm (R u-R v) := by
    change o • (S.coord (j+1)).symm (R u)-o • (S.coord (j+1)).symm (R v)=_
    rw [map_sub,smul_sub]
  have hPlain : ‖E u-E v‖ ≤ 12*H*exp kappa*r*i*normdiff := by
    rw [hErrEq,norm_smul,Real.norm_of_nonneg ho.le]
    calc
      o*‖(S.coord (j+1)).symm (R u-R v)‖ ≤ o*(3*(H*s*(2*i*normdiff))) :=
        mul_le_mul_of_nonneg_left ((S.inverse_bound _ _).trans (mul_le_mul_of_nonneg_left
          (hT.trans (mul_le_mul_of_nonneg_left hDis (mul_nonneg hH hS₀))) (by norm_num))) ho.le
      _ = _ := by dsimp only [s]; rw [←hScale]; ring
  have hAge : exp (delay*((j+1:ℕ):ℝ))*i ≤ exp delay := by
    change exp (delay*((j+1:ℕ):ℝ))*exp (-kappa*(j:ℝ)) ≤ _
    rw [←exp_add,exp_le_exp]
    push_cast
    have h := mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg j)
    linarith only [h]
  calc
    orbitBoxNorm (N (j+1)) (E u-E v) ≤ c*exp (delay*((j+1:ℕ):ℝ))*‖E u-E v‖ :=
      (hCompare _ _).2
    _ ≤ c*exp (delay*((j+1:ℕ):ℝ))*(12*H*exp kappa*r*i*normdiff) :=
      mul_le_mul_of_nonneg_left hPlain (mul_nonneg hc₀ (exp_pos _).le)
    _ = (exp (delay*((j+1:ℕ):ℝ))*i)*(12*H*c*exp kappa*r*normdiff) := by ring
    _ ≤ exp delay*(12*H*c*exp kappa*r*normdiff) :=
      mul_le_mul_of_nonneg_right hAge (by positivity)
    _ = _ := by dsimp only [rescaledTaylorConstant,c]; rw [exp_add]; ring

theorem liftedRescaledError_bound {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L)
    (hDeck : LiftDeckEquivariant L) {p : LiftState} {lo hi : ℝ}
    (hp : ∀ j : ℕ, ((L^[j]) p).2.2∈Icc lo hi)
    {A : ℕ→CenterVector→L[ℝ] CenterVector} {Λ : ℝ} (S : LiftedOrbitSplitting L p A Λ)
    (N : ℕ→Seminorm ℝ CenterVector) {C delay kappa : ℝ}
    (hDelay : 0 ≤ delay) (hκ : delay ≤ kappa)
    (hN : ∀ j v, ‖v‖ ≤ N j v ∧ N j v ≤ C*exp (delay*(j:ℝ))*‖v‖) :
    ∃ K : ℝ, 0≤K ∧ ∀ (r : ℝ), 0≤r → r≤1/2 → ∀ j : ℕ, ∀ u v : LiftState,
      orbitBoxNorm (N j) u≤r → orbitBoxNorm (N j) v≤r →
      orbitBoxNorm (N (j+1)) (liftedRescaledError S kappa j u-liftedRescaledError S kappa j v)
        ≤K*r*orbitBoxNorm (N j) (u-v) := by
  obtain ⟨H,hH,hT⟩ := uniform_lift_taylor_pair L hL hDeck lo hi
  exact ⟨rescaledTaylorConstant H C kappa delay, (by unfold rescaledTaylorConstant; positivity),
    liftedRescaledError_bound_with hH hT hp S N hDelay hκ hN⟩

#print axioms orbitBoxNorm_compare
#print axioms liftedRescaledStep_decompose
#print axioms liftedRescaledError_bound_with
#print axioms liftedRescaledError_bound

end
end BasinCrisis
