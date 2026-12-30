import NT.DynamicalSystems.BasinCrisis.CoupledNewtonStrip
import NT.DynamicalSystems.BasinCrisis.NewtonCohomologyLoss

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Componentwise bounds for the nine retained coefficients. The
residual sizes are separate, and may tend to zero. -/
structure NewtonColumnsBound {s : ℝ} (B : CoupledNewtonData (NewtonAnalytic s)) (K : ℝ) : Prop where
  U : ‖B.U.val‖ ≤ K
  T : ‖B.T.val‖ ≤ K
  D : ‖B.D.val‖ ≤ K
  fm : ‖B.fm.val‖ ≤ K
  fv : ‖B.fv.val‖ ≤ K
  sm : ‖B.sm.val‖ ≤ K
  sv : ‖B.sv.val‖ ≤ K
  tm : ‖B.tm.val‖ ≤ K
  tv : ‖B.tv.val‖ ≤ K

structure NewtonResidualsBound {s : ℝ} (B : CoupledNewtonData (NewtonAnalytic s)) (E : ℝ) : Prop where
  fast : ‖B.fastRhs.val‖ ≤ E
  slow : ‖B.slowRhs.val‖ ≤ E
  tangent : ‖B.tangentRhs.val‖ ≤ E

def newtonDirectionSize {s : ℝ} (p : NewtonDirections (NewtonAnalytic s)) : ℝ :=
  max ‖p.1.val‖ (max ‖p.2.1.val‖ (max ‖p.2.2.1.val‖ (max ‖p.2.2.2.1‖ ‖p.2.2.2.2‖)))

theorem newtonDirectionSize_le {s : ℝ} (p : NewtonDirections (NewtonAnalytic s)) (d : ℝ) :
    newtonDirectionSize p ≤ d ↔ ‖p.1.val‖ ≤ d ∧ ‖p.2.1.val‖ ≤ d ∧ ‖p.2.2.1.val‖ ≤ d ∧
      ‖p.2.2.2.1‖ ≤ d ∧ ‖p.2.2.2.2‖ ≤ d := by
  simp only [newtonDirectionSize, max_le_iff]

theorem newtonDirectionSize_nonneg {s : ℝ} (p : NewtonDirections (NewtonAnalytic s)) :
    0 ≤ newtonDirectionSize p :=
  (norm_nonneg _).trans (le_max_left _ _)

theorem newtonDirectionSize_add_smul {s : ℝ}
    (p q : NewtonDirections (NewtonAnalytic s)) (a : ℂ) :
    newtonDirectionSize (p + a • q) ≤ newtonDirectionSize p + ‖a‖ * newtonDirectionSize q := by
  have hp := (newtonDirectionSize_le p _).1 le_rfl
  have hq := (newtonDirectionSize_le q _).1 le_rfl
  have hb {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (u v : V)
      (hu : ‖u‖ ≤ newtonDirectionSize p) (hv : ‖v‖ ≤ newtonDirectionSize q) :
      ‖u+a • v‖ ≤ newtonDirectionSize p + ‖a‖*newtonDirectionSize q :=
    (norm_add_le _ _).trans (add_le_add hu
      ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))))
  exact (newtonDirectionSize_le (p+a • q) _).2
    ⟨hb p.1.val q.1.val hp.1 hq.1, hb p.2.1.val q.2.1.val hp.2.1 hq.2.1,
      hb p.2.2.1.val q.2.2.1.val hp.2.2.1 hq.2.2.1,
      hb p.2.2.2.1 q.2.2.2.1 hp.2.2.2.1 hq.2.2.2.1,
      hb p.2.2.2.2 q.2.2.2.2 hp.2.2.2.2 hq.2.2.2.2⟩

theorem newtonMean_norm_le {s : ℝ} (hs : 0 < s) (f : NewtonAnalytic s) :
    ‖newtonMean hs f‖ ≤ ‖f.val‖ := norm_stripMean_le hs _

theorem newtonRestrict_val_norm_le {R s : ℝ} (h : s ≤ R) (f : NewtonAnalytic R) :
    ‖(newtonRestrict h f).val‖ ≤ ‖f.val‖ := stripRestrict_norm_le h _

theorem newtonColumnsBound_map {R s K : ℝ} {B : CoupledNewtonData (NewtonAnalytic R)}
    (hB : NewtonColumnsBound B K) (h : s ≤ R) :
    NewtonColumnsBound (B.map (newtonRestrict h)) K := by
  exact ⟨(newtonRestrict_val_norm_le h _).trans hB.U,
    (newtonRestrict_val_norm_le h _).trans hB.T, (newtonRestrict_val_norm_le h _).trans hB.D,
    (newtonRestrict_val_norm_le h _).trans hB.fm, (newtonRestrict_val_norm_le h _).trans hB.fv,
    (newtonRestrict_val_norm_le h _).trans hB.sm, (newtonRestrict_val_norm_le h _).trans hB.sv,
    (newtonRestrict_val_norm_le h _).trans hB.tm, (newtonRestrict_val_norm_le h _).trans hB.tv⟩

theorem newtonResidualsBound_map {R s E : ℝ} {B : CoupledNewtonData (NewtonAnalytic R)}
    (hB : NewtonResidualsBound B E) (h : s ≤ R) :
    NewtonResidualsBound (B.map (newtonRestrict h)) E := by
  exact ⟨(newtonRestrict_val_norm_le h _).trans hB.fast,
    (newtonRestrict_val_norm_le h _).trans hB.slow, (newtonRestrict_val_norm_le h _).trans hB.tangent⟩

/-- A scalar division cost (K) follows from the lower bound (1/K)
on the actual mean pivot. -/
theorem newtonMean_div_bound {s : ℝ} (hs : 0 < s) {K : ℝ} (hK : 0 < K)
    (f c : NewtonAnalytic s) (h : K⁻¹ ≤ ‖newtonMean hs c‖) :
    ‖newtonMean hs f / newtonMean hs c‖ ≤ K*‖f.val‖ := by
  rw [norm_div]
  have hk : 0 < K⁻¹ := inv_pos.mpr hK
  calc
    _ ≤ ‖newtonMean hs f‖ / K⁻¹ := div_le_div_of_nonneg_left (norm_nonneg _) hk h
    _ = K*‖newtonMean hs f‖ := by rw [div_inv_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (newtonMean_norm_le hs f) hK.le

theorem newtonMean_pivot_nonzero {s : ℝ} (hs : 0 < s) {K : ℝ} (hK : 0 < K)
    (c : NewtonAnalytic s) (h : K⁻¹ ≤ ‖newtonMean hs c‖) : newtonMean hs c ≠ 0 :=
  norm_pos_iff.mp ((inv_pos.mpr hK).trans_le h)

theorem budget_pow_mono {K : ℝ} (hK : 2 ≤ K) {i j : ℕ} (h : i ≤ j) : K^i ≤ K^j :=
  pow_le_pow_right₀ (by linarith) h

theorem budget_weight_mono {K E : ℝ} (hK : 2 ≤ K) (hE : 0 ≤ E) {i j : ℕ} (h : i ≤ j) :
    K^i*E ≤ K^j*E := mul_le_mul_of_nonneg_right (budget_pow_mono hK h) hE

theorem budget_double {K E : ℝ} (hK : 2 ≤ K) (hE : 0 ≤ E) (n : ℕ) :
    K^n*E+K^n*E ≤ K^(n+1)*E := by
  rw [pow_succ]
  have h := mul_le_mul_of_nonneg_right hK (mul_nonneg (pow_nonneg (by linarith : 0 ≤ K) n) hE)
  nlinarith

theorem budget_product {a b K E : ℝ} {i j : ℕ} (hK : 2 ≤ K)
    (hb₀ : 0 ≤ b) (_ha : 0 ≤ a) (ha' : a ≤ K^i) (hb : b ≤ K^j*E) :
    a*b ≤ K^(i+j)*E := by
  calc
    _ ≤ K^i*(K^j*E) := mul_le_mul ha' hb hb₀ (pow_nonneg (by linarith) _)
    _ = _ := by rw [pow_add, mul_assoc]

theorem newtonBudget_mul {s : ℝ} {a b : NewtonAnalytic s} {K E : ℝ} {i j : ℕ}
    (hK : 2 ≤ K) (ha : ‖a.val‖ ≤ K^i) (hb : ‖b.val‖ ≤ K^j*E) :
    ‖(a*b).val‖ ≤ K^(i+j)*E :=
  (norm_mul_le _ _).trans (budget_product hK (norm_nonneg _) (norm_nonneg _) ha hb)

theorem newtonBudget_smul {s : ℝ} {a : ℂ} {b : NewtonAnalytic s} {K E : ℝ} {i j : ℕ}
    (hK : 2 ≤ K) (ha : ‖a‖ ≤ K^i) (hb : ‖b.val‖ ≤ K^j*E) :
    ‖(a • b).val‖ ≤ K^(i+j)*E :=
  (norm_smul_le _ _).trans (budget_product hK (norm_nonneg _) (norm_nonneg _) ha hb)

theorem newtonBudget_smul_left_weight {s : ℝ} {a : ℂ} {b : NewtonAnalytic s} {K E : ℝ} {i j : ℕ}
    (hK : 2 ≤ K) (ha : ‖a‖ ≤ K^i*E) (hb : ‖b.val‖ ≤ K^j) :
    ‖(a • b).val‖ ≤ K^(i+j)*E := by
  exact (norm_smul_le _ _).trans (by
    rw [mul_comm, add_comm i j]
    exact budget_product hK (norm_nonneg _) (norm_nonneg _) hb ha)

theorem newtonBudget_one {s : ℝ} : ‖(1 : NewtonAnalytic s).val‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le (by norm_num)).2
  intro z
  change ‖(1 : ℂ)‖ ≤ 1
  exact norm_one.le

/-- A convenient coefficient for the actual scalar solve on adjacent
strips. It can be dominated by a common budget (K) at the three
cohomology solves. -/
def newtonGapCost (R s : ℝ) (p : ℕ) (γ : ℝ) :=
  newtonCohomologyLossConstant p γ/(R-s)^(p+1)

theorem newton_cohomology_of_budget {R s γ τ α K : ℝ}
    (hs : 0 < s) (hsR : s < R) (hgap : R-s ≤ 1) (hγ : 0 < γ)
    (hα : α ∈ diophantineAngles γ τ) {p : ℕ} (hp : τ ≤ p)
    (hK : newtonGapCost R s p γ ≤ K)
    (f : NewtonAnalytic R) (hf : newtonMean (hs.trans hsR) f = 0) :
    ∃ u : NewtonAnalytic s, newtonMean hs u = 0 ∧
      newtonCohomology s α u = newtonRestrict hsR.le f ∧ ‖u.val‖ ≤ K*‖f.val‖ := by
  obtain ⟨u, hm, he, hn⟩ := newton_analytic_cohomology_loss hs hsR hgap hγ hα hp f hf
  refine ⟨u,hm,he,hn.trans ?_⟩
  calc
    _ = newtonGapCost R s p γ * ‖f.val‖ := by unfold newtonGapCost; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)

#print axioms newtonDirectionSize_add_smul
#print axioms newton_cohomology_of_budget

end
end CoupledNewtonData
end BasinCrisis
