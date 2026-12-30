import Witness.LanfordNearbyTangentProducts
import Witness.LanfordTangentWeakDefect
import Witness.LanfordMixedPrefix

namespace FeigenbaumTangency
open Set Function
noncomputable section

private theorem old_zeroJet_triangle (h d : oldSmoothEvenDirections) :
    oldDirectionJetNorm 0 (h+d)≤oldDirectionJetNorm 0 h+oldDirectionJetNorm 0 d := by
  change ‖oldRealFullJetLinear 0 (h+d)‖≤‖oldRealFullJetLinear 0 h‖+‖oldRealFullJetLinear 0 d‖
  rw [map_add]
  exact norm_add_le _ _

/-- A finite local second variation is uniformly bounded at the scaled
time. Its initial acceleration is first transported by the fixed tangent.
The remaining acceleration solves a forced recurrence, whose geometric
rate `lam²` is greater than the weak moving-tangent rate 16. -/
theorem LanfordBranchSetup.real_local_second_variation_bound
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U : ℝ → ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    {lam P P₄ J L D : ℝ} (hLam : 4<lam) (hLam₁ : lam≤5)
    (hP₀ : 1≤P) (hP₄₀ : 0≤P₄) (hJ : 0≤J) (hL : 0≤L) (hD : 0≤D)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) x‖≤P*lam^n*‖x‖)
    (hP₄ : ∀ x : CompletedOldRealJets 4, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 4)^[n]) x‖≤P₄*lam^n*‖x‖) :
    ∃ ε>0, ∃ C≥0, ∀ (g v z f : ℕ→ oldSmoothEvenDirections)
      (T : ℕ→ oldSmoothEvenDirections →ₗ[ℝ] oldSmoothEvenDirections)
      (n : ℕ) (r : ℝ), 0<r → lam^n*r≤1 →
      (∀ i, oldDirectionJetNorm 4 (g i)≤ε) →
      (∀ i≤n, oldDirectionJetNorm 4 (g i)≤ε*(lam^i*r)) →
      (∀ i x, x∈Icc (-1:ℝ) 1 → |iteratedDeriv 5 (F+(g i).val) x|≤J) →
      (∀ i h, (T i h).val=normalizedRealReturnTangent (F+(g i).val) h.val) →
      oldDirectionJetNorm 4 (v 0)≤D*r → oldDirectionJetNorm 4 (z 0)≤D*r →
      (∀ i<n, v (i+1)=T i (v i) ∧ z (i+1)=T i (z i)+f i ∧
        oldDirectionJetNorm 0 (f i)≤L*(oldDirectionJetNorm 4 (v i))^2) →
      ∀ k≤n, oldDirectionJetNorm 4 (v k)≤C*(lam^k*r) ∧
        oldDirectionJetNorm 0 (z k)≤C*(lam^k*r) := by
  have hLam' : 1<lam := (by norm_num : (1:ℝ)<4).trans hLam
  have hlam : 0<lam := zero_lt_one.trans hLam'
  have hSquare : (16:ℝ)<lam^2 := by nlinarith only [hLam, sq_nonneg (lam-4)]
  obtain ⟨η,hη,μ,hμ,K,hK,size,hG,hStep⟩ := B.real_nearby_adapted_tangent HB hLam' hP₀ hJ hP
  obtain ⟨ε₁,hε₁,Cw,hCw,hProd⟩ := B.real_nearby_tangent_products HB hLam' hLam₁ hP₀ hJ hP
  obtain ⟨ε₂,hε₂,Q,hQ,hMix⟩ := B.real_nearby_tangent_weak_defect
  obtain ⟨δ,hδ,hGrow⟩ := scaled_mixed_prefix hLam' hK
  let ε := min ε₁ (min (η/2) (min (ε₂/2) (δ/2)))
  have hε : 0<ε := lt_min hε₁ (lt_min (half_pos hη) (lt_min (half_pos hε₂) (half_pos hδ)))
  have hεE : 2*ε≤η := by linarith only [(min_le_right ε₁ _).trans (min_le_left (η/2) (min (ε₂/2) (δ/2)))]
  have hεQ : 2*ε≤ε₂ := by
    have hh : ε≤ε₂/2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith
  have hεδ : 2*ε≤δ := by
    have hh : ε≤δ/2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith
  let Bv := 2*P*D/μ
  let Bz := P₄*D
  let H := Q*(2*ε)*Bz+L*Bv^2
  let C := Bz+Cw*H/(lam^2-16)+Bv
  have hP₀' : 0≤P := zero_le_one.trans hP₀
  have hCw₀ : 0≤Cw := zero_le_one.trans hCw
  have hBv : 0≤Bv := by dsimp only [Bv]; positivity
  have hBz : 0≤Bz := by dsimp only [Bz]; positivity
  have hH : 0≤H := by dsimp only [H]; positivity
  have hC₀ : 0≤Cw*H/(lam^2-16) := div_nonneg (mul_nonneg hCw₀ hH) (sub_nonneg.mpr hSquare.le)
  have hC : 0≤C := add_nonneg (add_nonneg hBz hC₀) hBv
  refine ⟨ε,hε,C,hC,?_⟩
  intro g v z f T n r hr hScale hg hgSc h5 hT hv₀ hz₀ hRec
  let A := normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
    B.branch.critical_value B.real_scale_ne_zero
  let E := fun k : ℕ => 2*ε*(lam^k*r)
  let b := fun k : ℕ => (A^[k]) (z 0)
  have hEpos (k : ℕ) : 0<E k := by dsimp only [E]; positivity
  have hLate (k : ℕ) (hk : k≤n) : lam^k*r≤1 :=
    (mul_le_mul_of_nonneg_right (pow_right_mono₀ hLam'.le hk) hr.le).trans hScale
  have hEη (k : ℕ) (hk : k≤n) : E k≤η :=
    (mul_le_of_le_one_right (mul_nonneg (by norm_num) hε.le) (hLate k hk)).trans hεE
  have hEε₂ (k : ℕ) (hk : k≤n) : E k≤ε₂ :=
    (mul_le_of_le_one_right (mul_nonneg (by norm_num) hε.le) (hLate k hk)).trans hεQ
  have hgE (k : ℕ) (hk : k≤n) : oldDirectionJetNorm 4 (g k)≤E k/2 :=
    (hgSc k hk).trans_eq (by dsimp only [E]; ring)
  have hSize (k : ℕ) (hk : k<n) : size (v (k+1))≤lam*size (v k)+K*(lam^k*(2*ε*r))*size (v k) := by
    rw [(hRec k hk).1]
    refine (hStep (g k) (v k) (T k (v k)) (E k) (hEpos k) (hEη k hk.le) (hgE k hk.le)
      (fun x hx => h5 k x hx) (hT k (v k))).trans_eq ?_
    dsimp only [E]
    ring
  have hVstart : size (v 0)≤P*D*r :=
    ((hG _).2.trans (mul_le_mul_of_nonneg_left hv₀ hP₀')).trans_eq (by ring)
  have hGscale : lam^n*(2*ε*r)≤δ := by
    rw [show lam^n*(2*ε*r)=2*ε*(lam^n*r) by ring]
    exact (mul_le_of_le_one_right (mul_nonneg (by norm_num) hε.le) hScale).trans hεδ
  have hv (k : ℕ) (hk : k≤n) : oldDirectionJetNorm 4 (v k)≤Bv*(lam^k*r) := by
    have hh := hGrow (fun i => size (v i)) (2*ε*r) (P*D*r) n
      (by positivity) (by positivity) hGscale hVstart hSize k hk
    have he : Bv*(lam^k*r) = (2*lam^k*(P*D*r))/μ := by dsimp only [Bv]; ring
    rw [he]
    apply (le_div_iff₀ hμ).2
    rw [mul_comm]
    exact (hG _).1.trans hh
  have hb (k : ℕ) : oldDirectionJetNorm 4 (b k)≤Bz*(lam^k*r) := by
    change ‖oldRealJetDense 4 ((A^[k]) (z 0))‖≤_
    rw [←B.realJetLinearReturn_iterate_dense_eq]
    exact ((hP₄ _ k).trans (mul_le_mul_of_nonneg_left hz₀
      (mul_nonneg hP₄₀ (pow_nonneg hlam.le _)))).trans_eq (by dsimp only [Bz]; ring)
  have hbNext (k : ℕ) : b (k+1)=A (b k) := iterate_succ_apply' _ _ _
  let err := fun k => z k-b k
  let forced := fun k => T k (b k)-A (b k)+f k
  have hForcing (k : ℕ) (hk : k<n) : oldDirectionJetNorm 0 (forced k)≤H*(lam^k*r)^2 := by
    have hTan : oldDirectionJetNorm 0 (T k (b k)-A (b k))≤Q*E k*oldDirectionJetNorm 1 (b k) := by
      let d := T k (b k)-A (b k)
      apply (oldRealFullJet_norm_iff 0 d.val d.property.1
        (mul_nonneg (mul_nonneg hQ (hEpos k).le) (oldDirectionJetNorm_nonneg _ _))).2
      intro j hj x hx
      rw [Nat.eq_zero_of_le_zero hj,iteratedDeriv_zero]
      change |(T k (b k)).val x-(A (b k)).val x|≤_
      rw [hT k (b k)]
      exact hMix (g k) (b k) (E k) (hEpos k) (hEε₂ k hk.le)
        ((oldDirectionJetNorm_mono (by decide : 2≤4) _).trans (hgE k hk.le)) x hx
    have hs := (oldDirectionJetNorm_mono (by decide : 1≤4) (b k)).trans (hb k)
    have ht := mul_le_mul_of_nonneg_left hs (mul_nonneg hQ (hEpos k).le)
    have hf := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (oldDirectionJetNorm_nonneg _ _) (hv k hk.le) 2) hL
    exact ((old_zeroJet_triangle _ _).trans (add_le_add (hTan.trans ht)
      ((hRec k hk).2.2.trans hf))).trans_eq (by dsimp only [E,H]; ring)
  have hErrStep (k : ℕ) (hk : k<n) : err (k+1)=T k (err k)+forced k := by
    dsimp only [err,forced]
    rw [(hRec k hk).2.1,hbNext,map_sub]
    abel
  classical
  let e : ℕ → oldSmoothEvenDirections := fun k => if k<n then forced k else 0
  let w : ℕ→ oldSmoothEvenDirections := Nat.rec 0 (fun k wk => T k wk+e k)
  have hw (k : ℕ) (hk : k≤n) : w k=err k := by
    induction k with
    | zero => simp [w,err,b]
    | succ k ih =>
      have hk' : k<n := by omega
      change T k (w k)+e k=err (k+1)
      rw [ih hk'.le,hErrStep k hk']
      simp only [e,if_pos hk']
  have he (k : ℕ) : oldDirectionJetNorm 0 (e k)≤(H*r^2)*(lam^2)^k := by
    by_cases hk : k<n
    · rw [show e k=forced k from if_pos hk]
      exact (hForcing k hk).trans_eq (by rw [←pow_right_comm lam k 2]; ring)
    · rw [show e k=0 from if_neg hk]
      change ‖oldRealFullJetLinear 0 0‖≤_
      rw [map_zero,norm_zero]
      positivity
  have hTpow := hProd g T (fun i => (hg i).trans (min_le_left _ _)) h5 hT
  have hFor := realTangentSegment_forced_geometric T (oldDirectionJetNorm 0)
    (by change ‖oldRealFullJetLinear 0 0‖=0; rw [map_zero,norm_zero])
    old_zeroJet_triangle (by norm_num : (0:ℝ)≤16) hSquare hCw₀ hTpow w e
    (fun _ => rfl) he
  intro k hk
  refine ⟨(hv k hk).trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
    (mul_nonneg (pow_nonneg hlam.le _) hr.le)),?_⟩
  have hRhs := hFor 0 k
  change oldDirectionJetNorm 0 (w (0+k)-realTangentSegment T 0 k 0)≤_ at hRhs
  rw [zero_add,map_zero,sub_zero,hw k hk,pow_zero,mul_one] at hRhs
  have hErr : oldDirectionJetNorm 0 (err k)≤(Cw*H/(lam^2-16))*(lam^k*r)^2 := by
    refine hRhs.trans ?_
    calc
      _ ≤ Cw*(H*r^2)*((lam^2)^k/(lam^2-16)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (sub_le_self _ (by positivity)) (sub_nonneg.mpr hSquare.le)) (by positivity)
      _ = _ := by rw [←pow_right_comm lam k 2]; ring
  rw [show z k=err k+b k by dsimp only [err]; abel]
  refine (old_zeroJet_triangle _ _).trans
    ((add_le_add hErr ((oldDirectionJetNorm_mono (by decide : 0≤4) _).trans (hb k))).trans ?_)
  calc
    _ ≤ (Cw*H/(lam^2-16))*(lam^k*r)+Bz*(lam^k*r) :=
      add_le_add_left (mul_le_mul_of_nonneg_left
        (by rw [pow_two]; exact mul_le_of_le_one_right (by positivity) (hLate k hk)) hC₀) _
    _ = (Bz+Cw*H/(lam^2-16))*(lam^k*r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hBv)
      (mul_nonneg (pow_nonneg hlam.le _) hr.le)

#print axioms LanfordBranchSetup.real_local_second_variation_bound

end
end FeigenbaumTangency
