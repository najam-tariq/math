import Witness.LanfordActualScaledLocalOrbit

namespace FeigenbaumTangency
open Set Function Filter
open scoped Topology
noncomputable section

/-- A quadratic-size error at every step can be summed in the adapted
gauge without paying the power-bound constant at each iteration. -/
theorem iterate_error_of_geometric_forcing {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X→L[ℝ] X) {lam P D R : ℝ} (hLam : 1<lam) (hP₀ : 0≤P)
    (hP : ∀ x : X, ∀ k : ℕ, ‖(A^[k]) x‖≤P*lam^k*‖x‖)
    (hD : 0≤D) (hR : 0≤R)
    (y : ℕ→X) (n : ℕ)
    (hStep : ∀ k<n, ‖y (k+1)-A (y k)‖≤D*(lam^k)^2*R) :
    ∀ k≤n, ‖y k-(A^[k]) (y 0)‖≤(P*D/(lam*(lam-1)))*(lam^k)^2*R := by
  let z := fun k => y k-(A^[k]) (y 0)
  let G := iterateGrowthGauge (A : X→X) lam
  let C := P*D/(lam*(lam-1))
  have hlam : 0<lam := by linarith only [hLam]
  have hden : 0<lam*(lam-1) := mul_pos hlam (sub_pos.mpr hLam)
  have hC : 0≤C := div_nonneg (mul_nonneg hP₀ hD) hden.le
  have hId : C*lam*(lam-1)=P*D := by
    change P*D/(lam*(lam-1))*lam*(lam-1)=P*D
    rw [mul_assoc,div_mul_cancel₀ _ hden.ne']
  have hLocal (k : ℕ) (hk : k≤n) : G (z k)≤C*(lam^k)^2*R := by
    induction k with
    | zero =>
      have hz : z 0=0 := by change y 0-y 0=0; exact sub_self _
      rw [hz]
      exact (iterateGrowthGauge_norm_bounds A hlam hP 0).2.trans (by
        rw [norm_zero,mul_zero]; positivity)
    | succ k ih =>
      have hk' : k<n := by omega
      have hz : z (k+1)-A (z k)=y (k+1)-A (y k) := by
        change y (k+1)-(A^[k+1]) (y 0)-A (y k-(A^[k]) (y 0))=_
        rw [iterate_succ_apply',map_sub]
        abel
      have h := iterateGrowthGauge_step A hlam hP (z k) (z (k+1))
      rw [hz] at h
      refine h.trans ?_
      calc
        _ ≤ lam*(C*(lam^k)^2*R)+P*(D*(lam^k)^2*R) := add_le_add
          (mul_le_mul_of_nonneg_left (ih hk'.le) hlam.le)
          (mul_le_mul_of_nonneg_left (hStep k hk') hP₀)
        _ = C*(lam^(k+1))^2*R := by
          rw [pow_succ]
          linear_combination -(lam^k)^2*R*hId
  intro k hk
  exact (iterateGrowthGauge_norm_bounds A hlam hP (z k)).1.trans (hLocal k hk)

/-- The local weak comparison for the exact nonlinear prefix. Its error
is quadratic in the size scale of the orbit, uniformly through its depth. -/
theorem LanfordBranchSetup.real_return_prefix_weak_comparison
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q)
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1))
    {lam P D : ℝ} (hLam : 1<lam) (hP₀ : 0≤P) (_hD : 0≤D)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) x‖≤P*lam^n*‖x‖) :
    ∃ ε>0, ∃ C≥0, ∀ (G : ℝ→ℝ) (w : ℕ → oldSmoothEvenDirections) (t : ℝ) (n : ℕ),
      (∀ k≤n, EqOn ((normalizedRealReturn^[k]) G) (F+(w k).val) (Icc (-1:ℝ) 1) ∧
          oldDirectionJetNorm 4 (w k)≤D*lam^k*t^2) →
      (∀ k<n, oldDirectionJetNorm 4 (w k)≤ε) →
      ∀ k≤n, ‖oldRealJetDense 3 (w k)-((B.realJetLinearReturn 3)^[k]) (oldRealJetDense 3 (w 0))‖≤
        C*(lam^k)^2*t^4 := by
  obtain ⟨ε,hε,K,hK,hStep⟩ := B.real_nonlinear_return_weak_jet_error
  have hlam : 0<lam := by linarith only [hLam]
  let C := P*(K*D^2)/(lam*(lam-1))
  have hC : 0≤C := by dsimp [C]; exact div_nonneg (by positivity) (mul_nonneg hlam.le (by linarith only [hLam]))
  refine ⟨ε,hε,C,hC,fun G w t n hw hlocal => ?_⟩
  let I := Icc (-1:ℝ) 1
  let A := B.realJetLinearReturn 3
  let y := fun k => oldRealJetDense 3 (w k)
  have hErr (k : ℕ) (hk : k<n) : ‖y (k+1)-A (y k)‖≤(K*D^2)*(lam^k)^2*t^4 := by
    obtain ⟨hMap,d,hd,hE⟩ := hStep (w k) (hlocal k hk)
    let g := F+(w k).val
    have hMap' : MapsTo g I I := hMap
    have hScale : MapsTo (fun x => g 1*x) I I := by
      intro x hx
      apply abs_le.mp
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans
        (abs_le.mpr (hMap' (by norm_num [I] : (1:ℝ)∈I)))
    have hR := normalizedRealReturn_eqOn_preserved (by norm_num [I] : (1:ℝ)∈I)
      hScale hMap' (hw k hk.le).1
    have hNext : EqOn (normalizedRealReturn g) (F+(w (k+1)).val) I := by
      have hh := (hw (k+1) (Nat.succ_le_of_lt hk)).1
      rw [iterate_succ_apply'] at hh
      exact hR.symm.trans hh
    have hEqD : EqOn d.val (w (k+1)).val I := by
      intro x hx
      rw [hd]
      change normalizedRealReturn g x-normalizedRealReturn F x=(w (k+1)).val x
      have h := hNext hx
      change normalizedRealReturn g x=F x+(w (k+1)).val x at h
      linarith only [h,hFix hx]
    have hh3 := oldRealJetDense_eq_of_eqOn 3 d (w (k+1)) hEqD
    rw [hh3] at hE
    change ‖oldRealJetDense 3 (w (k+1))-B.realJetLinearReturn 3 (oldRealJetDense 3 (w k))‖ ≤ _
    apply hE.trans
    calc
      _ ≤ K*(D*lam^k*t^2)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (oldDirectionJetNorm_nonneg _ _) (hw k hk.le).2 2) hK
      _ = _ := by ring
  exact @iterate_error_of_geometric_forcing (CompletedOldRealJets 3)
    (completedOldRealJetSubmodule 3).normedAddCommGroup (completedOldRealJets_normedSpace 3)
    A lam P (K*D^2) (t^4) hLam hP₀ hP (mul_nonneg hK (sq_nonneg _)) (by positivity)
    y n hErr

#print axioms iterate_error_of_geometric_forcing
#print axioms LanfordBranchSetup.real_return_prefix_weak_comparison
end
end FeigenbaumTangency
