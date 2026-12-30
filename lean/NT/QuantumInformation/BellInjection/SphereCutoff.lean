import NT.QuantumInformation.BellInjection.GaussianSphere

open MeasureTheory ProbabilityTheory Set Metric
open scoped Classical NNReal ENNReal
namespace FastScramblers
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Globally Lipschitz substitute for angular projection. It agrees
with the exact direction outside the small-radius ball. -/
def radialClamp (r : ℝ) (x : E) : E := (max r ‖x‖)⁻¹ • x

lemma radialClamp_eq_direction {r : ℝ} (x : GaussianNonzero E) (hr : r ≤ ‖(x:E)‖) :
    radialClamp r (x:E) = (gaussianDirection E x : E) := by
  rw [radialClamp,max_eq_right hr]
  exact (homeomorphUnitSphereProd_apply_fst_coe E x).symm

theorem radialClamp_lipschitz {r : ℝ} (hr : 0<r) :
    LipschitzWith (Real.toNNReal (2/r)) (radialClamp (E := E) r) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  let a := max r ‖x‖
  let b := max r ‖y‖
  let d := dist x y
  have hra : r≤a := le_max_left _ _
  have hrb : r≤b := le_max_left _ _
  have ha : 0<a := hr.trans_le hra
  have hb : 0<b := hr.trans_le hrb
  have hyb : ‖y‖≤b := le_max_right _ _
  have hLip : LipschitzWith 1 (fun z : E => max r ‖z‖) := lipschitzWith_one_norm.const_max r
  have hab := (lipschitzWith_iff_dist_le_mul.mp hLip) y x
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_comm] at hab
  change |b-a|≤d at hab
  have hd : 0≤d := dist_nonneg
  have hsplit : a⁻¹ • x-b⁻¹ • y = a⁻¹ • (x-y)+(a⁻¹-b⁻¹) • y := by
    rw [smul_sub,sub_smul]
    abel
  have hfrac : a⁻¹-b⁻¹=(b-a)/(a*b) := by field_simp
  have hpos : 0≤a*b := mul_nonneg ha.le hb.le
  have hs : |a⁻¹-b⁻¹| * ‖y‖≤d/r := by
    rw [hfrac,abs_div,abs_of_nonneg hpos]
    calc
      _ = |b-a|/a*(‖y‖/b) := by ring
      _ ≤ |b-a|/a*1 := mul_le_mul_of_nonneg_left ((div_le_one hb).mpr hyb) (by positivity)
      _ = |b-a|/a := by rw [mul_one]
      _ ≤ d/a := div_le_div_of_nonneg_right hab ha.le
      _ ≤ _ := div_le_div_of_nonneg_left hd hr hra
  have hf : a⁻¹*‖x-y‖≤d/r := by
    rw [← dist_eq_norm,inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hd hr hra
  rw [Real.coe_toNNReal _ (by positivity),dist_eq_norm]
  change ‖a⁻¹ • x-b⁻¹ • y‖≤(2/r)*d
  rw [hsplit]
  calc
    _ ≤ ‖a⁻¹ • (x-y)‖+‖(a⁻¹-b⁻¹) • y‖ := norm_add_le _ _
    _ = a⁻¹*‖x-y‖+|a⁻¹-b⁻¹| * ‖y‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ha.le)]
    _ ≤ d/r+d/r := add_le_add hf hs
    _ = _ := by ring

/-- A Lipschitz sphere observable has an ambient extension of the
same Lipschitz constant and deviation from a chosen center at most
twice that constant. The clipping does not alter any sphere value. -/
theorem sphere_has_bounded_extension {L : ℝ≥0} {f : UnitSphere E → ℝ}
    (hf : LipschitzWith L f) (u₀ : UnitSphere E) :
    ∃ g : E → ℝ,LipschitzWith L g ∧ (∀ u : UnitSphere E,g (u:E)=f u) ∧
      (∀ x,|g x-f u₀| ≤ 2*(L:ℝ)) := by
  let S := sphere (0:E) 1
  let F := fun x : E => if h : x∈S then f ⟨x,h⟩ else f u₀
  have hF : LipschitzOnWith L F S := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    have h := (lipschitzWith_iff_dist_le_mul.mp hf) ⟨x,hx⟩ ⟨y,hy⟩
    simpa only [F,dif_pos hx,dif_pos hy] using h
  obtain ⟨g,hg,he⟩ := hF.extend_real
  let a := f u₀-2*(L:ℝ)
  let b := f u₀+2*(L:ℝ)
  have hab : a≤b := by dsimp only [a,b]; linarith [L.coe_nonneg]
  let k : E → ℝ := fun x => max a (min (g x) b)
  refine ⟨k,(hg.min_const b).const_max a,?_,?_⟩
  · intro u
    have hg' : g (u:E)=f u := (he u.2).symm.trans (by simp [F,u.2])
    have hdist : dist u u₀≤2 := by
      change dist (u:E) (u₀:E)≤2
      have hnorm (z : UnitSphere E) : ‖(z:E)‖=1 := mem_sphere_zero_iff_norm.mp z.2
      calc
        _ ≤ dist (u:E) (0:E)+dist (0:E) (u₀:E) := dist_triangle _ _ _
        _ = 2 := by rw [dist_zero_left,dist_zero_right,hnorm,hnorm]; norm_num
    have h := (lipschitzWith_iff_dist_le_mul.mp hf) u u₀
    rw [Real.dist_eq] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
    rw [abs_le] at h'
    have hlow : a≤g (u:E) := by rw [hg']; dsimp only [a]; linarith [h'.1]
    have hhigh : g (u:E)≤b := by rw [hg']; dsimp only [b]; linarith [h'.2]
    exact (show k (u:E)=g (u:E) by simp [k,min_eq_left hhigh,max_eq_right hlow]).trans hg'
  · intro x
    have hlow : a≤k x := le_max_left _ _
    have hhigh : k x≤b := max_le hab (min_le_right _ _)
    rw [abs_le]
    dsimp only [a,b] at hlow hhigh
    constructor <;> linarith

#print axioms radialClamp_lipschitz
#print axioms sphere_has_bounded_extension

end
end FastScramblers
