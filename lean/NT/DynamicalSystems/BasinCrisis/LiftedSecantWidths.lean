import NT.DynamicalSystems.BasinCrisis.LiftedSecantCone

namespace BasinCrisis

open Real Set Function Filter Finset
open scoped Topology BigOperators BasinCrisis

noncomputable section

def liftOrbitGap (L : LiftState→LiftState) (p q : LiftState) (j : ℕ) : LiftState :=
  (L^[j]) q-(L^[j]) p

def liftOrbitWidth (L : LiftState→LiftState) (p q : LiftState) (j : ℕ) : ℝ :=
  (liftOrbitGap L p q j).1

def normalizedSecant (d : LiftState) : CenterVector := d.1⁻¹ • d.2

def orbitSecantJet (L : LiftState→LiftState) (p q : LiftState) (j : ℕ) : LiftOperator :=
  averagedLiftDerivative L ((L^[j]) p) ((L^[j]) q)

theorem orbitSecantJet_action {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L)
    (p q : LiftState) (j : ℕ) :
    orbitSecantJet L p q j (liftOrbitGap L p q j)=liftOrbitGap L p q (j+1) := by
  unfold orbitSecantJet liftOrbitGap
  rw [averagedLiftDerivative_secant hL,iterate_succ_apply',iterate_succ_apply']

theorem normalizedSecant_smul (a : ℝ) (d : LiftState) (ha : a≠0) :
    normalizedSecant (a • d)=normalizedSecant d := by
  change (a*d.1)⁻¹ • (a • d.2)=d.1⁻¹ • d.2
  rw [mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ ha,mul_one]

theorem normalizedSecant_norm {d : LiftState} (hd : 0<d.1) (hc : ‖d.2‖≤d.1) :
    ‖normalizedSecant d‖≤1 := by
  unfold normalizedSecant
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),←div_eq_inv_mul]
  exact (div_le_iff₀ hd).mpr (by simpa only [one_mul] using hc)

theorem normalizedSecant_recovers {d : LiftState} (hd : d.1≠0) :
    d.1 • ((1:ℝ),normalizedSecant d)=d := by
  apply Prod.ext
  · change d.1*1=d.1
    rw [mul_one]
  · change d.1 • (d.1⁻¹ • d.2)=d.2
    rw [smul_smul,mul_inv_cancel₀ hd,one_smul]

set_option maxHeartbeats 1100000 in
theorem positive_orbit_secants {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L)
    {S : Set LiftState} (hS : Convex ℝ S) {Λ A B H : ℝ} (hJet : HorizontalConeJetBounds L S Λ A B H)
    (p q : LiftState) (hp : ∀ j : ℕ, ((L^[j]) p)∈S) (hq : ∀ j : ℕ, ((L^[j]) q)∈S)
    (hOrd : 0 < q.1-p.1) (hCone : ‖q.2-p.2‖≤q.1-p.1) :
    ∀ j, 0<liftOrbitWidth L p q j ∧ ‖(liftOrbitGap L p q j).2‖≤liftOrbitWidth L p q j := by
  have hΛ := zero_lt_one.trans hJet.expander
  intro j
  induction j with
  | zero => exact ⟨hOrd,hCone⟩
  | succ j ih =>
    let d := liftOrbitGap L p q j
    let D := orbitSecantJet L p q j
    let e := D (1,normalizedSecant d)
    have hd : 0<d.1 := ih.1
    have hRec : liftOrbitGap L p q (j+1)=d.1 • e := by
      rw [←orbitSecantJet_action hL]
      change D d=d.1 • D (1,normalizedSecant d)
      rw [←D.map_smul,normalizedSecant_recovers hd.ne']
    have hD : LiftedConeOperator D Λ A B :=
      (averagedLiftDerivative_cone hL hS hJet (hp j) (hq j)).1
    have he := hD.1 _ (normalizedSecant_norm hd ih.2)
    have hd₀ : 0<e.1 := hΛ.trans_le he.1
    constructor
    · unfold liftOrbitWidth
      rw [hRec]
      exact mul_pos hd hd₀
    · unfold liftOrbitWidth
      rw [hRec]
      change ‖d.1 • e.2‖≤d.1*e.1
      rw [norm_smul,Real.norm_of_nonneg hd.le]
      exact mul_le_mul_of_nonneg_left he.2 hd.le

theorem secant_expansion_and_slope {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L)
    {p q : LiftState} (j : ℕ) (h : 0<liftOrbitWidth L p q j) :
    let D := orbitSecantJet L p q j
    let d := liftOrbitGap L p q j
    let v := normalizedSecant d
    liftOrbitWidth L p q (j+1)=liftOrbitWidth L p q j*(D (1,v)).1 ∧
      normalizedSecant (liftOrbitGap L p q (j+1))=coneSlope D v := by
  let D := orbitSecantJet L p q j
  let d := liftOrbitGap L p q j
  let v := normalizedSecant d
  have hd : d.1≠0 := h.ne'
  have he : liftOrbitGap L p q (j+1)=d.1 • D (1,v) := by
    rw [←orbitSecantJet_action hL]
    change D d=d.1 • D (1,v)
    rw [←D.map_smul,normalizedSecant_recovers hd]
  refine ⟨(congrArg Prod.fst he),?_⟩
  rw [he,normalizedSecant_smul _ _ hd]
  rfl

theorem norm_liftOrbitGap_of_cone {L : LiftState→LiftState} {p q : LiftState} {j : ℕ}
    (h : 0<liftOrbitWidth L p q j ∧ ‖(liftOrbitGap L p q j).2‖≤liftOrbitWidth L p q j) :
    ‖liftOrbitGap L p q j‖=liftOrbitWidth L p q j := by
  unfold liftOrbitWidth at *
  rw [Prod.norm_mk,Real.norm_of_nonneg h.1.le,max_eq_left h.2]

theorem liftOrbitWidth_product {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L)
    {p q : LiftState} (h : ∀ j, 0<liftOrbitWidth L p q j) (n : ℕ) :
    liftOrbitWidth L p q n=liftOrbitWidth L p q 0*
      ∏ j ∈ range n, (orbitSecantJet L p q j (1,normalizedSecant (liftOrbitGap L p q j))).1 := by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [(secant_expansion_and_slope hL j (h j)).1,ih,Finset.prod_range_succ,mul_assoc]

#print axioms positive_orbit_secants
#print axioms secant_expansion_and_slope
#print axioms norm_liftOrbitGap_of_cone
#print axioms liftOrbitWidth_product

end
end BasinCrisis
