import Witness.LanfordAdaptedJetGrowth

namespace FeigenbaumTangency
open Set Function
noncomputable section

/-- Smallness on the final linear scale guarantees that the entire prefix
stays in the local region where the nonlinear estimate is valid. -/
theorem scaled_quadratic_prefix {lam K r : ℝ} (hLam : 1<lam) (hK : 0≤K) (hr : 0<r) :
    ∃ η>0, ∀ (X : ℕ→ℝ), (∀ k, 0≤X k) →
      (∀ k, X k≤r → X (k+1)≤lam*X k+K*(X k)^2) →
      ∀ n : ℕ, lam^n*X 0≤η → ∀ k≤n, X k≤r ∧ X k≤2*lam^k*X 0 := by
  let D := 4*K/(lam*(lam-1))
  let η := min (r/2) (1/(D+1))
  have hlam : 0<lam := by linarith only [hLam]
  have hD : 0≤D := div_nonneg (by positivity) (mul_nonneg hlam.le (by linarith only [hLam]))
  have hDen : 0<lam*(lam-1) := mul_pos hlam (sub_pos.mpr hLam)
  have hDId : D*lam*(lam-1)=4*K := by
    change 4*K/(lam*(lam-1))*lam*(lam-1)=_
    rw [mul_assoc,div_mul_cancel₀ _ hDen.ne']
  have hDp : 0<D+1 := by linarith
  refine ⟨η,lt_min (half_pos hr) (div_pos one_pos hDp),fun X hX hStep n hn => ?_⟩
  let B := fun k : ℕ => lam^k*(X 0+D*(X 0)^2*(lam^k-1))
  have hSmall (k : ℕ) (hk : k≤n) : lam^k*X 0≤η :=
    (mul_le_mul_of_nonneg_right (pow_right_mono₀ hLam.le hk) (hX 0)).trans hn
  have hEnvelope (k : ℕ) (hk : k≤n) : B k≤2*lam^k*X 0 ∧ 2*lam^k*X 0≤r := by
    have hScale := hSmall k hk
    have hProd : D*X 0*(lam^k-1)≤1 := by
      calc
        _ ≤ D*X 0*lam^k := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hD (hX 0))
        _ = D*(lam^k*X 0) := by ring
        _ ≤ D*(1/(D+1)) := mul_le_mul_of_nonneg_left (hScale.trans (min_le_right _ _)) hD
        _ ≤ 1 := by
          rw [mul_one_div,div_le_one₀ hDp]; linarith
    constructor
    · dsimp [B]
      calc
        _ = lam^k*(X 0*(1+D*X 0*(lam^k-1))) := by ring
        _ ≤ lam^k*(X 0*2) := by
          apply mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by linarith only [hProd]) (hX 0))
            (pow_nonneg hlam.le _)
        _ = _ := by ring
    · have h := hScale.trans (min_le_left (r/2) (1/(D+1)))
      linarith only [h]
  have hB (k : ℕ) (hk : k≤n) : X k≤B k := by
    induction k with
    | zero => simp [B]
    | succ k ih =>
      have hkn : k≤n := (Nat.le_succ k).trans hk
      have hbk := ih hkn
      have hEnv := hEnvelope k hkn
      have hKr : X k≤r := hbk.trans (hEnv.1.trans hEnv.2)
      calc
        _ ≤ lam*X k+K*(X k)^2 := hStep k hKr
        _ ≤ lam*B k+K*(2*lam^k*X 0)^2 := add_le_add
          (mul_le_mul_of_nonneg_left hbk hlam.le)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hX k) (hbk.trans hEnv.1) 2) hK)
        _ = B (k+1) := by
          dsimp [B]
          rw [pow_succ]
          linear_combination -(lam^k)^2*(X 0)^2*hDId
  intro k hk
  have h := (hB k hk).trans (hEnvelope k hk).1
  exact ⟨h.trans (hEnvelope k hk).2,h⟩

/-- The checked growth rate and nonlinear estimates keep the actual signed
return's local model in its chart through any horizon allowed by the initial
scaled size. The primitive input can be any representative of the same old
interval germ. -/
theorem LanfordBranchSetup.real_adapted_scaled_orbit
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1))
    {lam P : ℝ} (hLam : 1<lam) (hP₀ : 1≤P)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) x‖≤P*lam^n*‖x‖) :
    ∃ σ>0, ∃ C≥1, ∀ (G : ℝ→ℝ) (h : oldSmoothEvenDirections),
      EqOn G (F+h.val) (Icc (-1:ℝ) 1) → ∀ n : ℕ,
      lam^n*oldDirectionJetNorm 4 h≤σ →
      ∃ w : ℕ → oldSmoothEvenDirections, w 0=h ∧
        ∀ k≤n, EqOn ((normalizedRealReturn^[k]) G) (F+(w k).val) (Icc (-1:ℝ) 1) ∧
          oldDirectionJetNorm 4 (w k)≤C*lam^k*oldDirectionJetNorm 4 h := by
  obtain ⟨ε,hε,μ,hμ,K,hK,S,hS,hStep⟩ := B.real_adapted_nonlinear_jet_step HB hLam hP₀ hP
  obtain ⟨η,hη,hOrbit⟩ := scaled_quadratic_prefix hLam hK (mul_pos hμ hε)
  have hPpos : 0<P := by linarith only [hP₀]
  have hlam : 0<lam := by linarith only [hLam]
  let C := max 1 (2*P/μ)
  refine ⟨η/P,div_pos hη hPpos,C,le_max_left _ _,fun G h hInput n hn => ?_⟩
  classical
  let N := fun v : oldSmoothEvenDirections =>
    if hv : S v≤μ*ε then Classical.choose (hStep v hv).2 else 0
  let w := fun k : ℕ => (N^[k]) h
  have hNext (v : oldSmoothEvenDirections) (hv : S v≤μ*ε) :
      (N v).val=normalizedRealReturn (F+v.val)-normalizedRealReturn F ∧
      S (N v)≤lam*S v+K*(S v)^2 := by
    dsimp only [N]
    rw [dif_pos hv]
    exact Classical.choose_spec (hStep v hv).2
  have hSeq (k : ℕ) : w (k+1)=N (w k) := iterate_succ_apply' _ _ _
  have hFirst : w 0=h := rfl
  have hNon (k : ℕ) : 0≤S (w k) :=
    (mul_nonneg hμ.le (oldDirectionJetNorm_nonneg _ _)).trans (hS (w k)).1
  have hScale : lam^n*S (w 0)≤η := by
    rw [hFirst]
    calc
      _ ≤ lam^n*(P*oldDirectionJetNorm 4 h) :=
        mul_le_mul_of_nonneg_left (hS h).2 (pow_nonneg hlam.le _)
      _ = (lam^n*oldDirectionJetNorm 4 h)*P := by ring
      _ ≤ _ := (le_div_iff₀ hPpos).1 hn
  have hLocal (k : ℕ) (hk : k≤n) :
      S (w k)≤μ*ε ∧ S (w k)≤2*lam^k*S (w 0) := by
    exact hOrbit (S ∘ w) hNon (fun j hj => by
      change S (w (j+1))≤lam*S (w j)+K*(S (w j))^2
      rw [hSeq]
      exact (hNext _ hj).2) n hScale k hk
  refine ⟨w,hFirst,fun k hk => ⟨?_,?_⟩⟩
  · let I := Icc (-1:ℝ) 1
    induction k with
    | zero => rw [hFirst]; exact hInput
    | succ k ih =>
      have hk' : k≤n := (Nat.le_succ k).trans hk
      have hLocal' := (hLocal k hk').1
      let f := F+(w k).val
      have hMap : MapsTo f I I := (hStep (w k) hLocal').1
      have hScale : MapsTo (fun x => f 1*x) I I := by
        intro x hx
        apply abs_le.mp
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans
          (abs_le.mpr (hMap (by norm_num [I] : (1:ℝ)∈I)))
      have hR := normalizedRealReturn_eqOn_preserved (by norm_num [I] : (1:ℝ)∈I)
        hScale hMap (ih hk')
      rw [iterate_succ_apply']
      apply hR.trans
      intro x hx
      have hn' := congrFun (hNext (w k) hLocal').1 x
      rw [hSeq]
      change (N (w k)).val x=normalizedRealReturn f x-normalizedRealReturn F x at hn'
      change normalizedRealReturn f x=F x+(N (w k)).val x
      linarith only [hn',hFix hx]
  · have hBound := (hS (w k)).1.trans ((hLocal k hk).2.trans
      (mul_le_mul_of_nonneg_left ((hFirst ▸ (hS h).2)) (by positivity)))
    calc
      _ ≤ (2*lam^k*(P*oldDirectionJetNorm 4 h))/μ := (le_div_iff₀ hμ).2 (by
        rw [mul_comm (oldDirectionJetNorm 4 (w k))]; exact hBound)
      _ = (2*P/μ)*lam^k*oldDirectionJetNorm 4 h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hlam.le _))
        (oldDirectionJetNorm_nonneg _ _)

#print axioms scaled_quadratic_prefix
#print axioms LanfordBranchSetup.real_adapted_scaled_orbit
end
end FeigenbaumTangency
