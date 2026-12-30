import Witness.SquareChartFromAnalyticBranch

namespace FeigenbaumTangency

open Set Filter Function Polynomial
open scoped Topology Polynomial
noncomputable section

/-- An even polynomial has exactly the polynomial square read. -/
theorem even_polynomial_square_factor (p : ℝ[X]) (hp : Function.Even (fun x => p.eval x)) :
    ∃ Q : ℝ[X], ∀ x : ℝ, p.eval x = Q.eval (x ^ 2) := by
  have hOdd : IsOddField (fun x => (X*p).eval x) := by
    intro x
    change (X*p).eval (-x) = -((X*p).eval x)
    have hEq : p.eval (-x) = p.eval x := hp x
    simp [hEq]
  obtain ⟨Q,hQ⟩ := odd_polynomial_square_factor _ hOdd
  refine ⟨Q,fun x => ?_⟩
  have hEq : EqOn (fun x => p.eval x) (fun x => Q.eval (x^2)) ({0}ᶜ : Set ℝ) := by
    intro z hz
    have hz₀ : z ≠ 0 := hz
    have hh : z*p.eval z = z*Q.eval (z^2) := by simpa using hQ z
    exact mul_left_cancel₀ hz₀ hh
  exact hEq.closure p.continuous (Q.continuous.comp (continuous_id.pow 2))
    (by rw [(dense_compl_singleton (0:ℝ)).closure_eq]; trivial)

/-- The old symmetric interval maps onto the physical branch
range as far as needed for composition bounds. -/
theorem SquarePushforwardChart.old_mapsTo {F ψ W U : ℝ → ℝ} {lo hi : ℝ}
    (C : SquarePushforwardChart F ψ W U lo hi) :
    MapsTo F (Icc (-1) 1) (Icc lo hi) := by
  obtain ⟨r,hr,hEq⟩ := C.square_formula
  intro x hx
  have hx' : x ∈ Ioo (-r) r := ⟨by linarith only [hx.1,hr],by linarith only [hx.2,hr]⟩
  rw [hEq hx']
  change W (x^2) ∈ Icc lo hi
  refine C.W_range ⟨sq_nonneg _,?_⟩
  have h := pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
  simpa only [sq_abs,one_pow] using h

/-- Every even polynomial variation of the map comes from an
analytic postcomposition field, including at the critical value. -/
theorem SquarePushforwardChart.realizes_even_polynomial {F ψ W U : ℝ → ℝ} {lo hi : ℝ}
    (C : SquarePushforwardChart F ψ W U lo hi)
    (p : ℝ[X]) (hp : Function.Even (fun x => p.eval x)) :
    ∃ k : ℝ → ℝ, ContDiff ℝ shapeSmoothOrder k ∧ AnalyticOnNhd ℝ k (Icc lo hi) ∧
      EqOn (k ∘ F) (fun x => p.eval x) (Icc (-1) 1) := by
  obtain ⟨Q,hQ⟩ := even_polynomial_square_factor p hp
  have hQa (x : ℝ) : AnalyticAt ℝ (fun x => Q.eval x) x :=
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) Q) _ (mem_univ _)
  refine ⟨(fun x => Q.eval x) ∘ U,?_,fun y hy => (hQa _).comp (C.analyticU y hy),?_⟩
  · exact (contDiff_iff_contDiffAt.mpr fun x => (hQa x).contDiffAt.of_le le_top).comp C.smoothU
  obtain ⟨r,hr,hEq⟩ := C.square_formula
  intro x hx
  have hx' : x ∈ Ioo (-r) r := ⟨by linarith only [hx.1,hr],by linarith only [hx.2,hr]⟩
  have hSq : x^2 ∈ Icc (0:ℝ) 1 := by
    refine ⟨sq_nonneg _,?_⟩
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
  change Q.eval (U (F x)) = p.eval x
  have hF : F x = W (x^2) := hEq hx'
  have hU : U (W (x^2)) = x^2 := C.left_inverse hSq
  rw [hF,hU,hQ]

/-- Pull back a map normal by postcomposition. -/
def postcompositionNormal (F : ℝ → ℝ) (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) :
    (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := L (f ∘ F)
  map_add' f g := by rw [show (f+g) ∘ F = f ∘ F + g ∘ F from rfl,map_add]
  map_smul' r f := by rw [show (r • f) ∘ F = r • (f ∘ F) from rfl,map_smul]; rfl

/-- A finite-jet bound for a map normal transfers to fields
in the image coordinate, with no increase in order. -/
theorem postcompositionNormal_jet_bound {F : ℝ → ℝ} {lo hi : ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hR : MapsTo F (Icc (-1) 1) (Icc lo hi))
    (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hL : JetBoundedNormal L n (Icc (-1) 1) B) :
    ∃ A ≥ 0, JetBoundedNormal (postcompositionNormal F L) n (Icc lo hi) A := by
  obtain ⟨D,hD,hDJ⟩ := exists_finite_jet_bound hF n (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  let C := (n.factorial:ℝ)*D^n
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨B*C,mul_nonneg hB hC,fun f hf E hE hJ => ?_⟩
  have hComp : FiniteJetBound n (f ∘ F) (Icc (-1) 1) (C*E) := by
    intro i hi x hx
    have hi' : (i:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
    have h := norm_iteratedFDeriv_comp_le hf hF hi' x
      (C:=E) (D:=D) (fun j hj => by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
        exact hJ j (hj.trans hi) _ (hR hx)) (fun j hj hj' => by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
        exact (hDJ j (hj'.trans hi) _ hx).trans (le_self_pow₀ hD (by omega)))
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at h
    refine h.trans ?_
    calc
      _ = ((i.factorial:ℝ)*D^i)*E := by ring
      _ ≤ C*E := by
        apply mul_le_mul_of_nonneg_right _ hE
        exact mul_le_mul (by exact_mod_cast Nat.factorial_le hi)
          (pow_right_mono₀ hD hi) (by positivity) (by positivity)
  change |L (f ∘ F)| ≤ B*C*E
  rw [mul_assoc]
  exact hL _ (hf.comp hF) _ (mul_nonneg hC hE) hComp

/-- If a smooth even map variation detects the normal, there
is a detecting polynomial and hence an analytic image field.
The only functional inputs are finite-order continuity on the
old interval and locality on that interval. -/
theorem SquarePushforwardChart.detecting_analytic_postcomposition
    {F ψ W U : ℝ → ℝ} {lo hi : ℝ} (C : SquarePushforwardChart F ψ W U lo hi)
    (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hL : JetBoundedNormal L n (Icc (-1) 1) B)
    (hLocal : ∀ f g : ℝ → ℝ, EqOn f g (Icc (-1) 1) → L f = L g)
    {f : ℝ → ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) (hEven : Function.Even f)
    (hDetect : L f ≠ 0) :
    ∃ k : ℝ → ℝ, ContDiff ℝ shapeSmoothOrder k ∧ AnalyticOnNhd ℝ k (Icc lo hi) ∧
      postcompositionNormal F L k ≠ 0 := by
  let e := |L f| / (2*(1+B))
  have hlf : 0 < |L f| := abs_pos.mpr hDetect
  have hBp : 0 < 1+B := by linarith
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨p,hPe,hPJ⟩ := parity_field_polynomial_approximation n f hf
    (s:=1) (.inl rfl) (fun x => by simpa using hEven x) he
  let q := fun x => p.eval x
  have hQ : ContDiff ℝ shapeSmoothOrder q :=
    contDiff_iff_contDiffAt.mpr fun x =>
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p) x (mem_univ _)).contDiffAt.of_le le_top
  have hJE : FiniteJetBound n (q-f) (Icc (-1) 1) e := by
    intro i hi x hx
    have hOrder : (i:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
    rw [iteratedDeriv_sub (hQ.of_le hOrder).contDiffAt (hf.of_le hOrder).contDiffAt]
    exact (hPJ i hi _ hx).le
  have hA : |L (q-f)| ≤ B*e := hL _ (hQ.sub hf) _ he.le hJE
  have hLt : B*e < |L f| := by
    dsimp only [e]
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity : 0 < 2*(1+B))]
    nlinarith only [mul_pos hlf hBp,hlf]
  have hq : L q ≠ 0 := by
    intro hZ
    rw [map_sub,hZ,zero_sub,abs_neg] at hA
    exact (not_lt_of_ge hA) hLt
  obtain ⟨k,hKs,hKa,hEq⟩ := C.realizes_even_polynomial p (fun x => by simpa using hPe x)
  refine ⟨k,hKs,hKa,?_⟩
  change L (k ∘ F) ≠ 0
  rwa [hLocal _ _ hEq]

#print axioms even_polynomial_square_factor
#print axioms SquarePushforwardChart.old_mapsTo
#print axioms SquarePushforwardChart.realizes_even_polynomial
#print axioms postcompositionNormal_jet_bound
#print axioms SquarePushforwardChart.detecting_analytic_postcomposition

end
end FeigenbaumTangency
