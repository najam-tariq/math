import NT.DynamicalSystems.BasinCrisis.ConcaveHeightDrift

namespace BasinCrisis

open Set Function Real
noncomputable section

/-- Uniform positive drift in a half-open interval forces a
crossing step, at a time when the previous value is still in the
interval. -/
private theorem upward_drift_crossing
    (z : ℕ→ℝ) {lo hi c : ℝ} (hc : 0< c) (h0 : z 0∈Ico lo hi)
    (hStep : ∀ n, z n∈Ico lo hi → z n+c≤ z (n+1)) :
    ∃ n : ℕ, z n∈Ico lo hi ∧ hi≤ z (n+1) := by
  by_contra! h
  have hAll (n : ℕ) : z n∈Ico lo hi := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      refine ⟨?_,h n ih⟩
      linarith only [ih.1,hStep n ih,hc]
  obtain ⟨N,hN⟩ := sufficient_steps hc (hi-z 0)
  have hh := finite_drift (z:=fun n => -z n) c (N:=N) (fun n _ => by
    have h' := hStep n (hAll n)
    linarith only [h'])
  linarith only [hh,hN,(hAll N).2]

/-- Uniform negative drift forces the symmetric downward
crossing, with the previous value still in the interval. -/
private theorem downward_drift_crossing
    (z : ℕ→ℝ) {lo hi c : ℝ} (hc : 0< c) (h0 : z 0∈Ioc lo hi)
    (hStep : ∀ n, z n∈Ioc lo hi → z (n+1)≤ z n-c) :
    ∃ n : ℕ, z n∈Ioc lo hi ∧ z (n+1)≤ lo := by
  by_contra! h
  have hAll (n : ℕ) : z n∈Ioc lo hi := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      refine ⟨h n ih,?_⟩
      linarith only [ih.2,hStep n ih,hc]
  obtain ⟨N,hN⟩ := sufficient_steps hc (z 0-lo)
  have hh := finite_drift (z:=z) c (N:=N) (fun n _ => hStep n (hAll n))
  linarith only [hh,hN,(hAll N).1]

/-- The positive-drift crossing is the first exit from the interval. -/
theorem upward_drift_first_crossing
    (z : ℕ→ℝ) {lo hi c : ℝ} (hc : 0<c) (h0 : z 0∈Ico lo hi)
    (hStep : ∀ n, z n∈Ico lo hi → z n+c≤z (n+1)) :
    ∃ n : ℕ, (∀ i≤n, z i∈Ico lo hi) ∧ hi≤z (n+1) := by
  classical
  obtain ⟨n,_,he⟩ := upward_drift_crossing z hc h0 hStep
  have ex : ∃ n, hi≤z n := ⟨n+1,he⟩
  have hn : Nat.find ex ≠ 0 := by
    intro e
    exact h0.2.not_ge (e ▸ Nat.find_spec ex)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hAll (i : ℕ) (hIndex : i≤j) : z i∈Ico lo hi := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      have hp := ih (Nat.le_of_succ_le hIndex)
      refine ⟨by linarith only [hp.1,hStep i hp,hc],lt_of_not_ge (fun h => ?_)⟩
      have hh := Nat.find_min' ex h
      omega
  exact ⟨j,hAll,by simpa only [hj,Nat.succ_eq_add_one] using Nat.find_spec ex⟩

/-- The negative-drift crossing is the first exit from the interval. -/
theorem downward_drift_first_crossing
    (z : ℕ→ℝ) {lo hi c : ℝ} (hc : 0<c) (h0 : z 0∈Ioc lo hi)
    (hStep : ∀ n, z n∈Ioc lo hi → z (n+1)≤z n-c) :
    ∃ n : ℕ, (∀ i≤n, z i∈Ioc lo hi) ∧ z (n+1)≤lo := by
  classical
  obtain ⟨n,_,he⟩ := downward_drift_crossing z hc h0 hStep
  have ex : ∃ n, z n≤lo := ⟨n+1,he⟩
  have hn : Nat.find ex ≠ 0 := by
    intro e
    exact h0.1.not_ge (e ▸ Nat.find_spec ex)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hAll (i : ℕ) (hIndex : i≤j) : z i∈Ioc lo hi := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      have hp := ih (Nat.le_of_succ_le hIndex)
      refine ⟨lt_of_not_ge (fun h => ?_),by linarith only [hp.2,hStep i hp,hc]⟩
      have hh := Nat.find_min' ex h
      omega
  exact ⟨j,hAll,by simpa only [hj,Nat.succ_eq_add_one] using Nat.find_spec ex⟩

/-- Height brackets and first crossings for a possibly coupled
phase-height map. -/
def PrecriticalCenterBrackets {Θ : Type*} (F : Θ×ℝ→Θ×ℝ)
    (r d c C m M : ℝ) : Prop :=
  let A := Real.sqrt (m/C)*Real.sqrt d
  let B := Real.sqrt (4*M/c)*Real.sqrt d
  (0 < A ∧ A < B ∧ B < r) ∧
  (∀ θ, ∀ w∈Icc A B, (F (θ,w)).2∈Ioo A B) ∧
  (∀ θ, ∃ n : ℕ, (∀ i≤n, ((F^[i]) (θ,-A)).2∈Ico (-A) 0) ∧
    ((F^[n+1]) (θ,-A)).2∈Icc 0 B) ∧
  (∀ θ, ∃ n : ℕ, (∀ i≤n, ((F^[i]) (θ,-B)).2∈Ioc (-r) (-B)) ∧
    ((F^[n+1]) (θ,-B)).2≤ -r)

/-- The square-root brackets for an actual phase-height map.
The phase update may depend on height, and no invariant phase
or independent forcing is assumed. -/
theorem precritical_square_root_brackets
    {Θ : Type*} (F : Θ×ℝ→Θ×ℝ) {r d c C m M : ℝ}
    (hd : 0< d) (hc : 0< c) (hcC : c≤ C) (hm : 0< m) (hmM : m≤ M)
    (hRoom : Real.sqrt (4*M/c)*Real.sqrt d< r)
    (hDrift : ∀ θ w, |w|≤ r →
      m*d-(C/2)*w^2≤(F (θ,w)).2-w ∧ (F (θ,w)).2-w≤ M*d-(c/2)*w^2)
    (hMono : ∀ θ, MonotoneOn (fun w => (F (θ,w)).2) (Icc (-r) r)) :
    let A := Real.sqrt (m/C)*Real.sqrt d
    let B := Real.sqrt (4*M/c)*Real.sqrt d
    (0< A ∧ A< B ∧ B< r) ∧
    (∀ θ, ∀ w∈Icc A B, (F (θ,w)).2∈Ioo A B) ∧
    (∀ θ, ∃ n : ℕ, (∀ i≤n, ((F^[i]) (θ,-A)).2 ∈ Ico (-A) 0) ∧
      ((F^[n+1]) (θ,-A)).2 ∈ Icc 0 B) ∧
    (∀ θ, ∃ n : ℕ, (∀ i≤n, ((F^[i]) (θ,-B)).2 ∈ Ioc (-r) (-B)) ∧
      ((F^[n+1]) (θ,-B)).2 ≤ -r) := by
  dsimp only
  let A := Real.sqrt (m/C)*Real.sqrt d
  let B := Real.sqrt (4*M/c)*Real.sqrt d
  have hC : 0< C := hc.trans_le hcC
  have hM : 0< M := hm.trans_le hmM
  have hA : 0< A := mul_pos (Real.sqrt_pos.mpr (div_pos hm hC)) (Real.sqrt_pos.mpr hd)
  have hB : 0< B := mul_pos (Real.sqrt_pos.mpr (div_pos (by positivity : 0< 4*M) hc)) (Real.sqrt_pos.mpr hd)
  have hA2 : A^2=(m/C)*d := by unfold A; rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hd.le]
  have hB2 : B^2=(4*M/c)*d := by unfold B; rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hd.le]
  have hAB : A< B := by
    have hratio : m/C< 4*M/c := by
      apply (div_lt_div_iff₀ hC hc).2
      have hh₁ := mul_le_mul_of_nonneg_left hcC hm.le
      have hh₂ := mul_le_mul_of_nonneg_right hmM hC.le
      nlinarith only [hh₁,hh₂,mul_pos hM hC]
    exact mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (by positivity) hratio) (Real.sqrt_pos.mpr hd)
  have hr : 0< r := hB.trans hRoom
  have hPos (θ : Θ) (w : ℝ) (hw : |w|≤ A) : m*d/2 ≤ (F (θ,w)).2-w := by
    have hx : w^2≤ A^2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
    have hh := mul_le_mul_of_nonneg_left hx (by positivity : 0≤ C/2)
    have e : (C/2)*A^2=m*d/2 := by rw [hA2]; field_simp
    rw [e] at hh
    linarith only [(hDrift θ w (hw.trans (hAB.le.trans hRoom.le))).1,hh]
  have hNeg (θ : Θ) (w : ℝ) (hwB : B≤|w|) (hw : |w|≤ r) :
      (F (θ,w)).2-w ≤ -(M*d) := by
    have hx : B^2≤ w^2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ hB.le hwB 2
    have hh := mul_le_mul_of_nonneg_left hx (by positivity : 0≤ c/2)
    have e : (c/2)*B^2=2*M*d := by rw [hB2]; field_simp; ring
    rw [e] at hh
    linarith only [(hDrift θ w hw).2,hh]
  have hInA : A∈Icc (-r) r := ⟨by linarith,hAB.le.trans hRoom.le⟩
  have hInB : B∈Icc (-r) r := ⟨by linarith,hRoom.le⟩
  have hLow (θ : Θ) : A<(F (θ,A)).2 := by
    have hh := hPos θ A (by rw [abs_of_pos hA])
    linarith only [hh, show 0< m*d/2 by positivity]
  have hHigh (θ : Θ) : (F (θ,B)).2< B := by
    have hb : B=|B| := (abs_of_pos hB).symm
    have hh := hNeg θ B hb.le (hb.ge.trans hRoom.le)
    linarith only [hh,mul_pos hM hd]
  have hTrap (θ : Θ) {w : ℝ} (hw : w∈Icc A B) : (F (θ,w)).2∈Ioo A B := by
    have hIn : w∈Icc (-r) r := ⟨hInA.1.trans hw.1,hw.2.trans hInB.2⟩
    exact ⟨(hLow θ).trans_le (hMono θ hInA hIn hw.1),
      (hMono θ hIn hInB hw.2).trans_lt (hHigh θ)⟩
  refine ⟨⟨hA,hAB,hRoom⟩,fun θ w hw => hTrap θ hw,?_,?_⟩
  · intro θ
    let p (n : ℕ) := (F^[n]) (θ,-A)
    let z (n : ℕ) := (p n).2
    have hstep (n : ℕ) : p (n+1)=F (p n) := Function.iterate_succ_apply' _ _ _
    have hstep' (n : ℕ) : z (n+1)=(F ((p n).1,z n)).2 := by
      unfold z; rw [hstep]
    have hz (n : ℕ) (hn : z n∈Ico (-A) 0) : z n+m*d/2≤ z (n+1) := by
      rw [hstep']
      have hh := hPos (p n).1 (z n) (abs_le.mpr ⟨hn.1,hn.2.le.trans hA.le⟩)
      linarith only [hh]
    have h0 : z 0∈Ico (-A) 0 := ⟨le_rfl,neg_neg_of_pos hA⟩
    obtain ⟨n,hprior,hcross⟩ := upward_drift_first_crossing z (by positivity : 0< m*d/2) h0 hz
    have hn := hprior n le_rfl
    refine ⟨n,hprior,⟨hcross,?_⟩⟩
    change z (n+1) ≤ B
    rw [hstep']
    have hInt : z n∈Icc (-r) r := ⟨(neg_le_neg hInA.2).trans hn.1,hn.2.le.trans hr.le⟩
    exact (hMono (p n).1 hInt hInA (hn.2.le.trans hA.le)).trans
      (hTrap (p n).1 (show A∈Icc A B from ⟨le_rfl,hAB.le⟩)).2.le
  · intro θ
    let p (n : ℕ) := (F^[n]) (θ,-B)
    let z (n : ℕ) := (p n).2
    have hstep (n : ℕ) : p (n+1)=F (p n) := Function.iterate_succ_apply' _ _ _
    have hstep' (n : ℕ) : z (n+1)=(F ((p n).1,z n)).2 := by unfold z; rw [hstep]
    have hz (n : ℕ) (hn : z n∈Ioc (-r) (-B)) : z (n+1)≤ z n-M*d := by
      rw [hstep']
      have hZ : z n≤ 0 := hn.2.trans (neg_nonpos.mpr hB.le)
      have hh := hNeg (p n).1 (z n) (by rw [abs_of_nonpos hZ]; linarith [hn.2])
        (abs_le.mpr ⟨hn.1.le,hZ.trans hr.le⟩)
      linarith only [hh]
    have h0 : z 0∈Ioc (-r) (-B) := ⟨neg_lt_neg hRoom,le_rfl⟩
    exact downward_drift_first_crossing z (by positivity : 0< M*d) h0 hz

#print axioms upward_drift_first_crossing
#print axioms downward_drift_first_crossing
#print axioms precritical_square_root_brackets

end
end BasinCrisis
