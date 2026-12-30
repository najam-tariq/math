module
public import Bridge.Orthogonal

public section
namespace HS.Classified
open CFSG.Open Matrix HS.AlmostSimple.Quadratic
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable (K : Type) [Field K]

def tailBasis (n : ℕ) (ι : Type) :
    (Fin n ⊕ Fin n ⊕ ι → K) ≃ₗ[K] Space K (ι → K) n :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ K K).trans
    ((LinearEquiv.refl K (Fin n → K)).prodCongr (LinearEquiv.sumArrowLequivProdArrow _ _ K K))

def splitBasis (n : ℕ) :
    (Fin n ⊕ Fin n → K) ≃ₗ[K] Space K (Fin 0 → K) n :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ K K).trans
    ((LinearEquiv.refl K (Fin n → K)).prodCongr LinearEquiv.prodUnique.symm)

abbrev tailOne : QuadraticForm K (Unit → K) :=
  QuadraticMap.linMulLin (LinearMap.proj ()) (LinearMap.proj ())

abbrev tailTwo (b c : K) : QuadraticForm K (Fin 2 → K) :=
  let x : (Fin 2 → K) →ₗ[K] K := LinearMap.proj 0
  let y : (Fin 2 → K) →ₗ[K] K := LinearMap.proj 1
  QuadraticMap.linMulLin x x + b • QuadraticMap.linMulLin x y + c • QuadraticMap.linMulLin y y

theorem one_eq (v : Unit → K) : tailOne K v = v () ^ 2 := by simp [tailOne,sq]
theorem two_eq (b c : K) (v : Fin 2 → K) :
    tailTwo K b c v = v 0 ^ 2 + b * v 0 * v 1 + c * (v 1 ^ 2) := by
  simp [tailTwo, smul_eq_mul, sq, mul_assoc]

theorem one_aniso : (tailOne K).Anisotropic := by
  intro x hx
  rw [one_eq,pow_eq_zero_iff (by decide : 2 ≠ 0)] at hx
  ext i
  cases i
  exact hx

theorem two_aniso (b c : K) (hn : ∀ s : K, s^2 + b*s + c ≠ 0) : (tailTwo K b c).Anisotropic := by
  intro x hx
  rw [two_eq] at hx
  by_cases h : x 1 = 0
  · simp [h] at hx
    ext i
    fin_cases i
    · exact hx
    · exact h
  · exfalso
    apply hn (x 0 / x 1)
    field_simp
    linear_combination hx

theorem form_odd (n : ℕ) (v : Fin n ⊕ Fin n ⊕ Unit → K) :
    form (tailOne K) n (tailBasis K n Unit v) = StatedQuadOdd n K v := by
  rw [form_apply,one_eq]
  rfl

theorem form_plus (n : ℕ) (v : Fin n ⊕ Fin n → K) :
    form (0 : QuadraticForm K (Fin 0 → K)) n (splitBasis K n v) = StatedQuadPlus n K v := by
  rw [form_apply,QuadraticMap.zero_apply,add_zero]
  rfl

theorem form_minus (n : ℕ) (b c : K) (v : Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2 → K) :
    form (tailTwo K b c) (n-1) (tailBasis K (n-1) (Fin 2) v) = StatedQuadMinus n K b c v := by
  rw [form_apply,two_eq,StatedQuadMinus]
  simp only [add_assoc]
  rfl

#print axioms two_aniso
#print axioms form_odd
#print axioms form_plus
#print axioms form_minus
end
end HS.Classified
