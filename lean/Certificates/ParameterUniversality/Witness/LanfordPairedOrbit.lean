import Witness.LanfordAdaptedPairStep
import Witness.LanfordMixedPrefix

namespace FeigenbaumTangency
open Set Function
noncomputable section

/-- Two actual finite return orbits, represented by old-interval germs, have
a propagated separation and a mixed weak defect from linear transport.
The constant in the estimate is uniform in both their separation and depth. -/
theorem LanfordBranchSetup.real_return_paired_prefix
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U : ℝ → ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    {lam P J : ℝ} (hLam : 1<lam) (hP₀ : 1≤P) (hJ : 0≤J)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) x‖≤P*lam^n*‖x‖) :
    ∃ η>0, ∃ C≥0, ∃ M≥0, ∀ (G₁ G₂ : ℝ→ℝ)
      (w₁ w₂ : ℕ→ oldSmoothEvenDirections) (S D : ℝ) (n : ℕ),
      0≤S → 0≤D → lam^n*S≤η → oldDirectionJetNorm 4 (w₂ 0-w₁ 0)≤D →
      (∀ k≤n, EqOn ((normalizedRealReturn^[k]) G₁) (F+(w₁ k).val) (Icc (-1:ℝ) 1) ∧
        EqOn ((normalizedRealReturn^[k]) G₂) (F+(w₂ k).val) (Icc (-1:ℝ) 1) ∧
        oldDirectionJetNorm 4 (w₁ k)≤lam^k*S ∧ oldDirectionJetNorm 4 (w₂ k)≤lam^k*S ∧
        ∀ x∈Icc (-1:ℝ) 1, |iteratedDeriv 5 (F+(w₁ k).val) x|≤J) →
      ∀ k≤n,
        oldDirectionJetNorm 4 (w₂ k-w₁ k)≤M*lam^k*D ∧
        ‖oldRealJetDense 3 (w₂ k-w₁ k)-
          ((B.realJetLinearReturn 3)^[k]) (oldRealJetDense 3 (w₂ 0-w₁ 0))‖≤
          C*(lam^k)^2*S*D := by
  obtain ⟨ε,hε,μ,hμ,K,hK,size,hSize,hGerm,hPair⟩ :=
    B.real_adapted_nonlinear_pair_step HB hLam hP₀ hJ hP
  obtain ⟨ε',hε',Q,hQ,hWeak⟩ := B.real_return_two_input_weak_jet_estimate
  obtain ⟨ε'',hε'',_,_,hOne⟩ := B.real_nonlinear_return_weak_jet_error
  let A := B.realJetLinearReturn 3
  let I := Icc (-1:ℝ) 1
  let K₀ := max K (Q/μ)
  have hK₀ : 0≤K₀ := hK.trans (le_max_left _ _)
  have hPp : 0≤P := zero_le_one.trans hP₀
  have hlam : 0<lam := zero_lt_one.trans hLam
  have hDen : 0<lam*(lam-1) := mul_pos hlam (sub_pos.mpr hLam)
  obtain ⟨η,hη,hSum⟩ := @iterate_mixed_secant_error (CompletedOldRealJets 3)
    (completedOldRealJetSubmodule 3).normedAddCommGroup (completedOldRealJets_normedSpace 3)
    A lam P K₀ hLam hPp hK₀ hP
  obtain ⟨σ,hσ,hEnv⟩ := scaled_mixed_prefix hLam hK₀
  let C := P*(2*K₀*P)/(lam*(lam-1))
  let M := 2*P/μ
  have hC : 0≤C := div_nonneg (by positivity) hDen.le
  have hM : 0≤M := by dsimp only [M]; positivity
  refine ⟨min (min ε (min ε' ε'')) (min η σ),
    lt_min (lt_min hε (lt_min hε' hε'')) (lt_min hη hσ), C,hC,M,hM,?_⟩
  intro G₁ G₂ w₁ w₂ S D n hS hD hScale hInit hw
  let T := fun k => size (w₂ k-w₁ k)
  let y := fun k => oldRealJetDense 3 (w₂ k-w₁ k)
  have hNext (G : ℝ→ℝ) (w : ℕ→ oldSmoothEvenDirections) (k : ℕ)
      (hh : EqOn ((normalizedRealReturn^[k]) G) (F+(w k).val) I)
      (hh' : EqOn ((normalizedRealReturn^[k+1]) G) (F+(w (k+1)).val) I)
      (hMap : MapsTo (F+(w k).val) I I) :
      EqOn (normalizedRealReturn (F+(w k).val)) (F+(w (k+1)).val) I := by
    have h1 : (1:ℝ)∈I := by norm_num [I]
    have hScaleMap : MapsTo (fun x => (F+(w k).val) 1*x) I I := by
      intro x hx
      apply abs_le.mp
      rw [abs_mul]
      exact mul_le_one₀ (abs_le.mpr (hMap h1)) (abs_nonneg _) (abs_le.mpr hx)
    rw [iterate_succ_apply'] at hh'
    exact (normalizedRealReturn_eqOn_preserved h1 hScaleMap hMap hh).symm.trans hh'
  have hStep (k : ℕ) (hk : k<n) :
      T (k+1)≤lam*T k+K₀*(lam^k*S)*T k ∧
      ‖y (k+1)-A (y k)‖≤K₀*(lam^k*S)*T k := by
    let E := lam^k*S
    have hE : 0≤E := mul_nonneg (pow_nonneg hlam.le _) hS
    have hL := (mul_le_mul_of_nonneg_right (pow_right_mono₀ hLam.le hk.le) hS).trans hScale
    have hL' := hL.trans (min_le_left _ _)
    obtain ⟨h₁,h₂,h₁E,h₂E,hFifth⟩ := hw k hk.le
    obtain ⟨hMap₁,d₁,hd₁,_⟩ := hOne (w₁ k) (h₁E.trans (hL'.trans
      ((min_le_right _ _).trans (min_le_right _ _))))
    obtain ⟨hMap₂,d₂,hd₂,_⟩ := hOne (w₂ k) (h₂E.trans (hL'.trans
      ((min_le_right _ _).trans (min_le_right _ _))))
    have hR₁ := hNext G₁ w₁ k h₁ (hw (k+1) (by omega)).1 hMap₁
    have hR₂ := hNext G₂ w₂ k h₂ (hw (k+1) (by omega)).2.1 hMap₂
    let d := d₂-d₁
    have hd : d.val=normalizedRealReturn (F+(w₂ k).val)-normalizedRealReturn (F+(w₁ k).val) := by
      change d₂.val-d₁.val=_
      rw [hd₁,hd₂]
      abel
    have hEq : EqOn d.val (w₂ (k+1)-w₁ (k+1)).val I := by
      intro x hx
      rw [hd]
      change normalizedRealReturn (F+(w₂ k).val) x-normalizedRealReturn (F+(w₁ k).val) x =
        (w₂ (k+1)).val x-(w₁ (k+1)).val x
      rw [hR₁ hx,hR₂ hx]
      simp only [Pi.add_apply]
      ring
    have hS₀ : 0≤T k := (mul_nonneg hμ.le (oldDirectionJetNorm_nonneg _ _)).trans (hSize _).1
    have hSbound : oldDirectionJetNorm 4 (w₂ k-w₁ k) ≤ T k/μ :=
      (le_div_iff₀ hμ).2 (by rw [mul_comm]; exact (hSize _).1)
    have hMain := hPair (w₁ k) (w₂ k) d E ⟨hE,hL'.trans (min_le_left _ _)⟩
      h₁E h₂E hFifth hd
    have hW := hWeak (w₁ k) (w₂ k) d E
      ⟨hE,hL'.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ h₁E h₂E hd
    constructor
    · change size (w₂ (k+1)-w₁ (k+1)) ≤ _
      rw [←hGerm _ _ hEq]
      exact hMain.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hE) hS₀) _)
    · change ‖oldRealJetDense 3 (w₂ (k+1)-w₁ (k+1))-A (y k)‖≤_
      rw [←oldRealJetDense_eq_of_eqOn 3 _ _ hEq]
      exact hW.trans ((mul_le_mul_of_nonneg_left hSbound (mul_nonneg hQ hE)).trans_eq
        (show Q*E*(T k/μ) = (Q/μ)*E*T k by ring) |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hE) hS₀))
  have hT0 : 0≤T 0 := (mul_nonneg hμ.le (oldDirectionJetNorm_nonneg _ _)).trans (hSize _).1
  have hStart : T 0≤P*D := (hSize _).2.trans (mul_le_mul_of_nonneg_left hInit hPp)
  have hPD := mul_nonneg hPp hD
  intro k hk
  have hh := hEnv T S (P*D) n hS hPD
    (hScale.trans ((min_le_right _ _).trans (min_le_right _ _))) hStart
    (fun j hj => (hStep j hj).1) k hk
  have hHH := hSum T y S (P*D) n hS hPD hT0
    (hScale.trans ((min_le_right _ _).trans (min_le_left _ _))) hStart
    (fun j hj => (hStep j hj).1) (fun j hj => (hStep j hj).2) k hk
  refine ⟨?_, hHH.trans_eq ?_⟩
  · rw [show M*lam^k*D = (2*lam^k*(P*D))/μ by dsimp only [M]; ring]
    apply (le_div_iff₀ hμ).2
    calc
      oldDirectionJetNorm 4 (w₂ k-w₁ k)*μ ≤ T k := by rw [mul_comm]; exact (hSize _).1
      _ ≤ 2*lam^k*(P*D) := hh
  · dsimp only [C]
    ring

#print axioms LanfordBranchSetup.real_return_paired_prefix

end
end FeigenbaumTangency
