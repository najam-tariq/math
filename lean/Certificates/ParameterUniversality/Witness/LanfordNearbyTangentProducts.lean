import Witness.LanfordTangentJetBounds
import Witness.LanfordTangentSegment
import Witness.LanfordWeakTangentPrincipal

namespace FeigenbaumTangency
open Set Function
noncomputable section

/-- A common adapted gauge bounds the exact tangent of each nearby return,
with a linear perturbation of the fixed map's growth rate. -/
theorem LanfordBranchSetup.real_nearby_adapted_tangent
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U : ℝ → ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    {lam P J : ℝ} (hLam : 1<lam) (hP₀ : 1≤ P) (hJ : 0≤ J)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) x‖≤ P*lam^n*‖x‖) :
    ∃ η>0, ∃ μ>0, ∃ K≥0, ∃ size : oldSmoothEvenDirections → ℝ,
      (∀ h, μ*oldDirectionJetNorm 4 h≤ size h ∧ size h≤ P*oldDirectionJetNorm 4 h) ∧
      ∀ (g h d : oldSmoothEvenDirections) (E : ℝ), 0<E → E≤η →
        oldDirectionJetNorm 4 g≤ E/2 →
        (∀ x∈Icc (-1:ℝ) 1, |iteratedDeriv 5 (F+g.val) x|≤ J) →
        d.val=normalizedRealReturnTangent (F+g.val) h.val →
        size d≤(lam+K*E)*size h := by
  obtain ⟨η,hη,Q,hQ,C,hC,hStep⟩ := B.real_nearby_tangent_jet_bounds HB hJ
  let μ := min 1 ((lam-7/10)/(C+1))
  let A := B.realJetLinearReturn 3
  let G := fun h : oldSmoothEvenDirections => iterateGrowthGauge A lam (oldRealJetDense 3 h)
  let S := oldDirectionJetNorm 4
  let size := fun h => max (G h) (μ*S h)
  let K := P*Q/μ
  have hlam : 0<lam := zero_lt_one.trans hLam
  have hPp : 0≤ P := zero_le_one.trans hP₀
  have hgap : 0<lam-(7:ℝ)/10 := by linarith only [hLam]
  have hCp : 0<C+1 := by linarith only [hC]
  have hμ : 0<μ := lt_min (by norm_num) (div_pos hgap hCp)
  have hμ₁ : μ≤1 := min_le_left _ _
  have hμC : (7:ℝ)/10+μ*C≤ lam := by
    have h := (le_div_iff₀ hCp).1 (min_le_right 1 ((lam-7/10)/(C+1)))
    linarith only [h,hμ.le]
  have hK : 0≤ K := div_nonneg (mul_nonneg hPp hQ) hμ.le
  have hGauge (h : oldSmoothEvenDirections) :
      oldDirectionJetNorm 3 h≤ G h ∧ G h≤ P*oldDirectionJetNorm 3 h :=
    @iterateGrowthGauge_norm_bounds (CompletedOldRealJets 3)
      (completedOldRealJetSubmodule 3).normedAddCommGroup A lam P hlam hP (oldRealJetDense 3 h)
  have hSize (h : oldSmoothEvenDirections) : μ*S h≤ size h ∧ size h≤ P*S h := by
    refine ⟨le_max_right _ _,max_le ?_ ?_⟩
    · exact (hGauge h).2.trans (mul_le_mul_of_nonneg_left
        (oldDirectionJetNorm_mono (by decide : 3≤4) h) hPp)
    · exact mul_le_mul_of_nonneg_right (hμ₁.trans hP₀) (oldDirectionJetNorm_nonneg 4 h)
  refine ⟨η,hη,μ,hμ,K,hK,size,hSize,?_⟩
  intro g h d E hE hEη hg h5 hd
  obtain ⟨d',hd',hW,hT⟩ := hStep g h E hE hEη hg h5
  have he : d'=d := Subtype.ext (hd'.trans hd.symm)
  subst d'
  have hSμ : S h≤ size h/μ := (le_div_iff₀ hμ).2 (by rw [mul_comm]; exact (hSize h).1)
  have hErr : P*(Q*E*S h)≤ K*E*size h := by
    calc
      _ ≤ P*(Q*E*(size h/μ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSμ (mul_nonneg hQ hE.le)) hPp
      _ = _ := by dsimp only [K]; ring
  have hGw : G d≤ lam*size h+K*E*size h := by
    have hb := @iterateGrowthGauge_step (CompletedOldRealJets 3)
      (completedOldRealJetSubmodule 3).normedAddCommGroup (completedOldRealJets_normedSpace 3)
      A lam P hlam hP (oldRealJetDense 3 h) (oldRealJetDense 3 d)
    exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hlam.le)
      ((mul_le_mul_of_nonneg_left hW hPp).trans hErr))
  have hSize0 : 0≤ size h := (mul_nonneg hμ.le (oldDirectionJetNorm_nonneg _ _)).trans (hSize h).1
  have hST : μ*S d≤ lam*size h+K*E*size h := by
    have hh := mul_le_mul_of_nonneg_left hT hμ.le
    rw [mul_max_of_nonneg _ _ hμ.le] at hh
    refine hh.trans (max_le ?_ ?_)
    · exact ((mul_le_of_le_one_left (oldDirectionJetNorm_nonneg _ _) hμ₁).trans (hGauge d).1).trans hGw
    · calc
        _ = (7:ℝ)/10*(μ*S h)+(μ*C)*oldDirectionJetNorm 3 h := by ring
        _ ≤ (7:ℝ)/10*size h+(μ*C)*size h :=
          add_le_add (mul_le_mul_of_nonneg_left (hSize h).1 (by norm_num))
            (mul_le_mul_of_nonneg_left ((hGauge h).1.trans (le_max_left _ _)) (mul_nonneg hμ.le hC))
        _ = ((7:ℝ)/10+μ*C)*size h := by ring
        _ ≤ lam*size h := mul_le_mul_of_nonneg_right hμC hSize0
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (mul_nonneg hK hE.le) hSize0)
  exact (max_le hGw hST).trans_eq (by ring)

private theorem old_weak_triangle (h d : oldSmoothEvenDirections) :
    oldDirectionJetNorm 0 (h+d)≤ oldDirectionJetNorm 0 h+oldDirectionJetNorm 0 d := by
  change ‖oldRealFullJetLinear 0 (h+d)‖≤‖oldRealFullJetLinear 0 h‖+‖oldRealFullJetLinear 0 d‖
  rw [map_add]
  exact norm_add_le _ _

/-- Real nearby tangent products grow in the weak norm with rate 16,
below the square of the certified expanding rate. This is an exact
nonautonomous estimate, uniform in the length of any such segment. -/
theorem LanfordBranchSetup.real_nearby_tangent_products
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U : ℝ → ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    {lam P J : ℝ} (hLam : 1<lam) (hLam₁ : lam≤5) (hP₀ : 1≤ P) (hJ : 0≤ J)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) x‖≤ P*lam^n*‖x‖) :
    ∃ ε>0, ∃ C≥1, ∀ (g : ℕ → oldSmoothEvenDirections)
      (T : ℕ → oldSmoothEvenDirections →ₗ[ℝ] oldSmoothEvenDirections),
      (∀ i, oldDirectionJetNorm 4 (g i)≤ε) →
      (∀ i x, x∈Icc (-1:ℝ) 1 → |iteratedDeriv 5 (F+(g i).val) x|≤ J) →
      (∀ i h, (T i h).val=normalizedRealReturnTangent (F+(g i).val) h.val) →
      ∀ i n h, oldDirectionJetNorm 0 (realTangentSegment T i n h)≤
        C*(16:ℝ)^n*oldDirectionJetNorm 0 h := by
  obtain ⟨η,hη,μ,hμ,K,hK,size,hSize,hStep⟩ := B.real_nearby_adapted_tangent HB hLam hP₀ hJ hP
  obtain ⟨D,hD,hSplit⟩ := B.real_nearby_tangent_blocks HB hJ
  let E := min η (min (1/100) (1/(K+1)))
  have hK' : 0<K+1 := by linarith only [hK]
  have hE : 0<E := lt_min hη (lt_min (by norm_num) (one_div_pos.mpr hK'))
  have hEη : E≤η := min_le_left _ _
  have hE₀ : E≤(1:ℝ)/100 := (min_le_right _ _).trans (min_le_left _ _)
  have hKE : K*E≤1 := by
    have hh : E≤1/(K+1) := (min_le_right _ _).trans (min_le_right _ _)
    have hu := (le_div_iff₀ hK').1 hh
    nlinarith only [hu,hE]
  let C := max 1 ((P/μ)*D/(16-15))
  have hC : 1≤ C := le_max_left _ _
  have hC₀ : 0≤ C := zero_le_one.trans hC
  have hBalance : (P/μ)*D≤ C*((16:ℝ)-15) :=
    (div_le_iff₀ (by norm_num : (0:ℝ)<16-15)).1 (le_max_right _ _)
  refine ⟨E/2,half_pos hE,C,hC,?_⟩
  intro g T hg h5 hT
  have hEhalf : E/2≤ E := by linarith only [hE]
  have hStrongStep (i : ℕ) (h : oldSmoothEvenDirections) : size (T i h)≤6*size h := by
    have hSize0 : 0≤ size h := (mul_nonneg hμ.le (oldDirectionJetNorm_nonneg _ _)).trans (hSize h).1
    exact (hStep (g i) h (T i h) E hE hEη (hg i) (h5 i) (hT i h)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hLam₁,hKE]) hSize0)
  have hProd (i n : ℕ) (h : oldSmoothEvenDirections) :
      size (realTangentSegment T i n h)≤(6:ℝ)^n*size h := by
    induction n generalizing i h with
    | zero => simp [realTangentSegment]
    | succ n ih =>
      rw [realTangentSegment,LinearMap.comp_apply]
      exact ((ih (i+1) (T i h)).trans
        (mul_le_mul_of_nonneg_left (hStrongStep i h) (pow_nonneg (by norm_num) _))).trans_eq (by ring)
  have hHigh (i n : ℕ) (h : oldSmoothEvenDirections) :
      oldDirectionJetNorm 4 (realTangentSegment T i n h)≤(P/μ)*(6:ℝ)^n*oldDirectionJetNorm 4 h := by
    have hh := ((hSize _).1.trans (hProd i n h)).trans
      (mul_le_mul_of_nonneg_left (hSize h).2 (pow_nonneg (by norm_num) _))
    rw [mul_comm (μ:ℝ)] at hh
    exact ((le_div_iff₀ hμ).2 hh).trans_eq (by ring)
  have hLocal (i : ℕ) := hSplit (g i) ((hg i).trans (hEhalf.trans hE₀)) (h5 i)
  choose Q R hQR hQ hR using hLocal
  have hDec (i : ℕ) : T i=Q i+R i := by
    ext h : 1
    apply Subtype.ext
    exact (hT i h).trans (hQR i h).symm
  -- The proof of the abstract product bound gives this same constant
  -- independent of the chosen sequence, so it can be used uniformly here.
  intro i n
  induction n generalizing i with
  | zero =>
    intro h
    simpa only [realTangentSegment,LinearMap.id_apply,pow_zero,mul_one,one_mul] using
      mul_le_mul_of_nonneg_right hC (oldDirectionJetNorm_nonneg 0 h)
  | succ n ih =>
    intro h
    rw [realTangentSegment,LinearMap.comp_apply,hDec i,LinearMap.add_apply,map_add]
    have hq := (ih (i+1) (Q i h)).trans
      (mul_le_mul_of_nonneg_left (hQ i h) (mul_nonneg hC₀ (by positivity)))
    have hr := (oldDirectionJetNorm_mono (by decide : 0≤4) _).trans
      ((hHigh (i+1) n (R i h)).trans
        (mul_le_mul_of_nonneg_left (hR i h) (by positivity)))
    have hc : (P/μ)*(6:ℝ)^n*(D*oldDirectionJetNorm 0 h)≤
        (P/μ)*(16:ℝ)^n*(D*oldDirectionJetNorm 0 h) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity))
        (mul_nonneg hD (oldDirectionJetNorm_nonneg 0 h))
    calc
      _ ≤ C*(16:ℝ)^n*(15*oldDirectionJetNorm 0 h)+(P/μ)*(16:ℝ)^n*(D*oldDirectionJetNorm 0 h) :=
        (old_weak_triangle _ _).trans (add_le_add hq (hr.trans hc))
      _ = (C*15+(P/μ)*D)*((16:ℝ)^n*oldDirectionJetNorm 0 h) := by ring
      _ ≤ (C*16)*((16:ℝ)^n*oldDirectionJetNorm 0 h) :=
        mul_le_mul_of_nonneg_right (by linarith only [hBalance])
          (mul_nonneg (by positivity) (oldDirectionJetNorm_nonneg 0 h))
      _ = C*(16:ℝ)^(n+1)*oldDirectionJetNorm 0 h := by rw [pow_succ]; ring

#print axioms LanfordBranchSetup.real_nearby_adapted_tangent
#print axioms LanfordBranchSetup.real_nearby_tangent_products

end
end FeigenbaumTangency
