import Witness.LanfordDyadicCenterEquation

namespace FeigenbaumTangency
open Set Function
noncomputable section

def lanfordOldInterval : Set ℝ := Icc (-1:ℝ) 1

/-- Only value estimates on the old interval are required in the
raw four-iterate comparison. -/
structure OldTipControl (F : ℝ → ℝ) (L M : ℝ) : Prop where
  tip : F 0=1
  even : ∀ x ∈ lanfordOldInterval, F (-x)=F x
  decreasing : AntitoneOn F (Icc (0:ℝ) 1)
  lip_nonneg : 0 ≤ L
  quad_nonneg : 0 ≤ M
  lipschitz : ∀ x ∈ lanfordOldInterval, ∀ y ∈ lanfordOldInterval, |F x-F y| ≤ L*|x-y|
  quadratic : ∀ x ∈ lanfordOldInterval, |F x-1| ≤ M*x^2

/-- The two evaluations needed by a step lie in the old interval
whenever its scale is strictly between -1 and 0 and its next inner
value at the farthest argument is positive. -/
def OldTipStepWindow (F : ℝ → ℝ) : Prop :=
  F 1 ∈ Ioo (-1:ℝ) 0 ∧ 0 < F (F 1)

theorem OldTipControl.congr {F G : ℝ → ℝ} {L M : ℝ}
    (h : OldTipControl F L M) (hEq : EqOn G F lanfordOldInterval) : OldTipControl G L M := by
  have h0 : (0:ℝ) ∈ lanfordOldInterval := by norm_num [lanfordOldInterval]
  have hpos : Icc (0:ℝ) 1 ⊆ lanfordOldInterval := Icc_subset_Icc_left (by norm_num)
  refine ⟨(hEq h0).trans h.tip,?_,?_,h.lip_nonneg,h.quad_nonneg,?_,?_⟩
  · intro x hx
    have hn : -x ∈ lanfordOldInterval := abs_le.mp (by rw [abs_neg]; exact abs_le.mpr hx)
    rw [hEq hn,hEq hx,h.even x hx]
  · intro x hx y hy hxy
    rw [hEq (hpos hx),hEq (hpos hy)]
    exact h.decreasing hx hy hxy
  · intro x hx y hy
    rw [hEq hx,hEq hy]
    exact h.lipschitz x hx y hy
  · intro x hx
    rw [hEq hx]
    exact h.quadratic x hx

theorem OldTipControl.weaken {F : ℝ → ℝ} {L M L' M' : ℝ}
    (h : OldTipControl F L M) (hL : L≤L') (hM : M≤M') : OldTipControl F L' M' :=
  ⟨h.tip,h.even,h.decreasing,h.lip_nonneg.trans hL,h.quad_nonneg.trans hM,
    fun x hx y hy => (h.lipschitz x hx y hy).trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _)),
    fun x hx => (h.quadratic x hx).trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))⟩

theorem OldTipControl.eq_abs {F : ℝ → ℝ} {L M : ℝ}
    (h : OldTipControl F L M) {x : ℝ} (hx : x ∈ lanfordOldInterval) : F x=F |x| := by
  by_cases h0 : 0 ≤ x
  · rw [abs_of_nonneg h0]
  · rw [abs_of_neg (lt_of_not_ge h0),h.even x hx]

/-- Value control propagates without differentiating the approximating
maps and with no division by their *next* endpoint. -/
theorem OldTipControl.normalizedRealReturn {F : ℝ → ℝ} {L M : ℝ}
    (h : OldTipControl F L M) (hW : OldTipStepWindow F) :
    OldTipControl (normalizedRealReturn F) (L^2) (L*M) := by
  let a := F 1
  let I := lanfordOldInterval
  let K := Icc (0:ℝ) 1
  have ha : a<0 := hW.1.2
  have ha1 : |a|≤1 := by rw [abs_of_neg ha]; linarith only [hW.1.1]
  have h1 : (1:ℝ) ∈ I := by norm_num [I,lanfordOldInterval]
  have h0K : (0:ℝ)∈K := by norm_num [K]
  have hK : K ⊆ I := Icc_subset_Icc_left (by norm_num)
  have hU (x : ℝ) (hx : x ∈ I) : a*x ∈ I := by
    apply abs_le.mp
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg a) (abs_le.mpr hx)).trans ha1
  have hV (x : ℝ) (hx : x ∈ I) : F (a*x) ∈ K := by
    have hAx : |a*x| ≤ |a| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg a) (abs_le.mpr hx)
    have hAin : |a| ∈ K := ⟨abs_nonneg _,ha1⟩
    have hAxK : |a*x| ∈ K := ⟨abs_nonneg _,hAx.trans ha1⟩
    rw [h.eq_abs (hU x hx)]
    refine ⟨?_,(h.decreasing h0K hAxK hAxK.1).trans_eq h.tip⟩
    exact (hW.2.le.trans_eq (h.eq_abs (abs_le.mp ha1))).trans (h.decreasing hAxK hAin hAx)
  refine ⟨?_,?_,?_,pow_nonneg h.lip_nonneg _,
    mul_nonneg h.lip_nonneg h.quad_nonneg,?_,?_⟩
  · change F (F (a*0))/a=1
    rw [mul_zero,h.tip,div_self ha.ne]
  · intro x hx
    change F (F (a*(-x)))/a=F (F (a*x))/a
    rw [mul_neg,h.even _ (hU x hx)]
  · intro x hx y hy hxy
    have hux := hU x (hK hx)
    have huy := hU y (hK hy)
    have hax : |a*x| ∈ K := ⟨abs_nonneg _,abs_le.mpr hux⟩
    have hay : |a*y| ∈ K := ⟨abs_nonneg _,abs_le.mpr huy⟩
    have hxy' : |a*x| ≤ |a*y| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg hy.1]
      exact mul_le_mul_of_nonneg_left hxy (abs_nonneg _)
    have hInn : F (a*y) ≤ F (a*x) := by
      rw [h.eq_abs hux,h.eq_abs huy]
      exact h.decreasing hax hay hxy'
    change F (F (a*y))/a ≤ F (F (a*x))/a
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (h.decreasing (hV y (hK hy)) (hV x (hK hx)) hInn)
      (inv_nonpos.mpr ha.le)
  · intro x hx y hy
    change |F (F (a*x))/a-F (F (a*y))/a| ≤ L^2*|x-y|
    rw [←sub_div,abs_div,div_le_iff₀ (abs_pos.mpr ha.ne)]
    have hInn := h.lipschitz _ (hU x hx) _ (hU y hy)
    have hOut := h.lipschitz _ (hK (hV x hx)) _ (hK (hV y hy))
    have hTrue := hOut.trans (mul_le_mul_of_nonneg_left hInn h.lip_nonneg)
    rw [←mul_sub,abs_mul] at hTrue
    exact hTrue.trans_eq (by ring)
  · intro x hx
    change |F (F (a*x))/a-1| ≤ L*M*x^2
    rw [show F (F (a*x))/a-1=(F (F (a*x))-F 1)/a by
      change _ - 1 = (_-a)/a; rw [sub_div,div_self ha.ne],
      abs_div,div_le_iff₀ (abs_pos.mpr ha.ne)]
    have hq := h.quadratic _ (hU x hx)
    have hLip := h.lipschitz _ (hK (hV x hx)) _ h1
    have ha2 : a^2≤|a| := by
      rw [←sq_abs a,pow_two]
      exact mul_le_of_le_one_right (abs_nonneg _) ha1
    calc
      _ ≤ L*|F (a*x)-1| := hLip
      _ ≤ L*(M*(a*x)^2) := mul_le_mul_of_nonneg_left hq h.lip_nonneg
      _ = (L*M*x^2)*a^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha2 (by positivity [h.lip_nonneg,h.quad_nonneg])

theorem raw_four_eq_at_one {F : ℝ → ℝ} (h0 : F 0=1) :
    (F^[4]) 0=F (F (F 1)) := by
  simp only [show (4:ℕ)=3+1 from rfl,iterate_succ_apply',show (3:ℕ)=2+1 from rfl,
    show (2:ℕ)=1+1 from rfl,iterate_zero_apply,h0]

/-- At a small endpoint the raw next doubled equation has only the
inherited zero. The statement is valid at the inherited zero itself. -/
theorem OldTipControl.raw_four_zero_iff {F : ℝ → ℝ} {L M : ℝ}
    (h : OldTipControl F L M) (ha : |F 1|≤1)
    (hsmall : M*(F 1)^2≤2) (hsep : L*M*|F 1|<1) :
    (F^[4]) 0=0 ↔ F 1=0 := by
  let a := F 1
  have haI : a ∈ lanfordOldInterval := abs_le.mp ha
  have haK : |a| ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _,ha⟩
  have hq := h.quadratic a haI
  have hIn : F a ∈ lanfordOldInterval := by
    refine ⟨by linarith only [hsmall,(abs_le.mp hq).1],?_⟩
    rw [h.eq_abs haI]
    exact (h.decreasing (by norm_num) haK haK.1).trans_eq h.tip
  have h1 : (1:ℝ) ∈ lanfordOldInterval := by norm_num [lanfordOldInterval]
  have hD : |(F^[4]) 0-a|≤L*M*a^2 := by
    rw [raw_four_eq_at_one h.tip]
    exact (h.lipschitz _ hIn _ h1).trans
      ((mul_le_mul_of_nonneg_left hq h.lip_nonneg).trans_eq (mul_assoc _ _ _).symm)
  constructor
  · intro hz
    by_contra hne
    have hapos : 0 < |a| := abs_pos.mpr hne
    rw [hz,zero_sub,abs_neg,←sq_abs a,pow_two,←mul_assoc] at hD
    have hD' : 1*|a| ≤ L*M*|a| *|a| := by simpa only [one_mul] using hD
    exact (not_le_of_gt hsep) (le_of_mul_le_mul_right hD' hapos)
  · intro haz
    rw [raw_four_eq_at_one h.tip,show F 1=0 from haz,h.tip,haz]

/-- The prior normalized map is a scalar conjugate of the raw return
as long as the *prior* scale is nonzero, even at its own endpoint zero. -/
theorem normalizedRealReturn_raw_iterate_zero_iff {F : ℝ → ℝ} (h0 : F 0=1) {n : ℕ}
    (hn : realReturnScale F n ≠ 0) (k : ℕ) :
    ((((normalizedRealReturn^[n]) F)^[k]) 0=0) ↔ (F^[2^n*k]) 0=0 := by
  let S := fun x => realReturnScale F n*x
  have hS : Semiconj S ((normalizedRealReturn^[n]) F) (F^[2^n]) := by
    intro x
    rw [normalizedRealReturn_iterate_scale h0 hn]
    dsimp only [S]
    field_simp [hn]
  have hh := hS.iterate_right k 0
  simp only [S,mul_zero,←Function.iterate_mul] at hh
  rw [←hh,mul_eq_zero,or_iff_right hn]

#print axioms OldTipControl.weaken
#print axioms OldTipControl.normalizedRealReturn
#print axioms raw_four_eq_at_one
#print axioms OldTipControl.raw_four_zero_iff
#print axioms normalizedRealReturn_raw_iterate_zero_iff

end
end FeigenbaumTangency
