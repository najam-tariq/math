import NT.Shared.KontsevichIntegrals.Hermitian
import Mathlib.Data.Matrix.Basis

namespace KontsevichExternal

open KontsevichPotential MvPolynomial Matrix
open scoped Matrix BigOperators NNReal

noncomputable section

variable {n : ℕ}

def unitVariance (n : ℕ) : Coord n → ℝ≥0 :=
  coordinateVariance fun _ => 1

def reCoord (e : Upper n) : Coord n := .inr (e,false)

def imCoord (e : Upper n) : Coord n := .inr (e,true)

theorem unitVariance_diag (i : Fin n) : unitVariance n (.inl i)=1 := by
  simp [unitVariance,coordinateVariance,coordinatePrecision]

theorem unitVariance_re (e : Upper n) : unitVariance n (reCoord e)=1/2 := by
  norm_num [unitVariance,reCoord,coordinateVariance,coordinatePrecision,one_div]

theorem unitVariance_im (e : Upper n) : unitVariance n (imCoord e)=1/2 := by
  norm_num [unitVariance,imCoord,coordinateVariance,coordinatePrecision,one_div]

/-- The operator that pairs with the transposed matrix entry at Λ = I. -/
def entryDiff (i j : Fin n) : Poly (Coord n) →ₗ[ℂ] Poly (Coord n) :=
  if h : i < j then
    (1/2:ℂ) • (pderiv (reCoord ⟨(i,j),h⟩)).toLinearMap -
      (Complex.I/2) • (pderiv (imCoord ⟨(i,j),h⟩)).toLinearMap
  else if h : j < i then
    (1/2:ℂ) • (pderiv (reCoord ⟨(j,i),h⟩)).toLinearMap +
      (Complex.I/2) • (pderiv (imCoord ⟨(j,i),h⟩)).toLinearMap
  else (pderiv (.inl i)).toLinearMap

@[simp] theorem entryDiff_diag (i : Fin n) (p : Poly (Coord n)) :
    entryDiff i i p=pderiv (.inl i) p := by
  simp [entryDiff]

theorem entryDiff_upper {i j : Fin n} (h : i<j) (p : Poly (Coord n)) :
    entryDiff i j p =
      C (1/2:ℂ)*pderiv (reCoord ⟨(i,j),h⟩) p -
      C (Complex.I/2)*pderiv (imCoord ⟨(i,j),h⟩) p := by
  simp [entryDiff,dif_pos h,smul_eq_C_mul]

theorem entryDiff_lower {i j : Fin n} (h : i<j) (p : Poly (Coord n)) :
    entryDiff j i p =
      C (1/2:ℂ)*pderiv (reCoord ⟨(i,j),h⟩) p +
      C (Complex.I/2)*pderiv (imCoord ⟨(i,j),h⟩) p := by
  simp [entryDiff,dif_neg h.asymm,dif_pos h,smul_eq_C_mul]

theorem entryDiff_mul (i j : Fin n) (p q : Poly (Coord n)) :
    entryDiff i j (p*q)=entryDiff i j p*q+p*entryDiff i j q := by
  rcases lt_trichotomy i j with h | h | h
  · simp only [entryDiff_upper h,pderiv_mul]
    ring
  · subst j
    simp only [entryDiff_diag,pderiv_mul]
  · simp only [entryDiff_lower h,pderiv_mul]
    ring

theorem entryDiff_one (i j : Fin n) : entryDiff i j 1=0 := by
  have h := entryDiff_mul i j 1 1
  simp only [one_mul,mul_one] at h
  linear_combination -h

private theorem wick_C_X_mul (w : Coord n → ℝ≥0) (c : ℂ) (z : Coord n) (p : Poly (Coord n)) :
    wick w (C c*X z*p)=(c*((w z:ℝ):ℂ))*wick w (pderiv z p) := by
  rw [mul_assoc,← smul_eq_C_mul,map_smul,wick_X_mul,smul_eq_mul]
  ring

private theorem wick_C_mul (w : Coord n → ℝ≥0) (c : ℂ) (p : Poly (Coord n)) :
    wick w (C c*p)=c*wick w p := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

/-- Gaussian integration by parts for a matrix entry, at identity precision. -/
theorem wick_transposed_entry (i j : Fin n) (p : Poly (Coord n)) :
    wick (unitVariance n) (hermitianEntry j i*p)=wick (unitVariance n) (entryDiff i j p) := by
  rcases lt_trichotomy i j with h | h | h
  · rw [hermitianEntry_lower h,entryDiff_upper h,sub_mul,map_sub,map_sub]
    simp only [realVar,imagVar,reCoord,imCoord]
    rw [wick_X_mul,wick_C_X_mul,wick_C_mul,wick_C_mul]
    simp [unitVariance,coordinateVariance,coordinatePrecision,div_eq_mul_inv,mul_assoc,one_add_one_eq_two]
  · subst j
    rw [hermitianEntry_diag,entryDiff_diag,diagVar,wick_X_mul,unitVariance_diag]
    simp
  · rw [hermitianEntry_upper h,entryDiff_lower h,add_mul,map_add,map_add]
    simp only [realVar,imagVar,reCoord,imCoord]
    rw [wick_X_mul,wick_C_X_mul,wick_C_mul,wick_C_mul]
    simp [unitVariance,coordinateVariance,coordinatePrecision,div_eq_mul_inv,mul_assoc,one_add_one_eq_two]

/-- The transposed pairing gives Kronecker δ in both matrix indices. -/
theorem entryDiff_entry (i j a b : Fin n) :
    entryDiff i j (hermitianEntry a b) = if a=i ∧ b=j then 1 else 0 := by
  classical
  rcases lt_trichotomy i j with hij | hij | hij <;>
    rcases lt_trichotomy a b with hab | hab | hab
  · rw [hermitianEntry_upper hab,entryDiff_upper hij]
    by_cases he : (a,b)=(i,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp [realVar,imagVar,reCoord,imCoord]
      try rw [← C_mul,← C_sub,← C_1]
      norm_num [div_mul_eq_mul_div,Complex.I_mul_I]
    · have he' : ¬(a=i ∧ b=j) := fun h => he (Prod.ext h.1 h.2)
      simp [realVar,imagVar,reCoord,imCoord,Subtype.ext_iff,he,he']
  · subst b
    rw [hermitianEntry_diag,entryDiff_upper hij]
    have hn : ¬(a=i ∧ a=j) := fun h => hij.ne (h.1.symm.trans h.2)
    simp [diagVar,reCoord,imCoord,hn]
  · rw [hermitianEntry_lower hab,entryDiff_upper hij]
    have hn : ¬(a=i ∧ b=j) := fun h => hij.asymm (h.1 ▸ h.2 ▸ hab)
    by_cases he : (b,a)=(i,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp [realVar,imagVar,reCoord,imCoord,hn]
      try rw [← C_mul,← C_add]
      norm_num [div_mul_eq_mul_div,Complex.I_mul_I]
    · simp [realVar,imagVar,reCoord,imCoord,Subtype.ext_iff,he,hn]
  · subst j
    rw [hermitianEntry_upper hab,entryDiff_diag]
    have hn : ¬(a=i ∧ b=i) := fun h => hab.ne (h.1.trans h.2.symm)
    simp [realVar,imagVar,hn]
  · subst j b
    simp [diagVar,Pi.single_apply,eq_comm]
  · subst j
    rw [hermitianEntry_lower hab,entryDiff_diag]
    have hn : ¬(a=i ∧ b=i) := fun h => hab.ne (h.2.trans h.1.symm)
    simp [realVar,imagVar,hn]
  · rw [hermitianEntry_upper hab,entryDiff_lower hij]
    have hn : ¬(a=i ∧ b=j) := fun h => hij.asymm (h.1 ▸ h.2 ▸ hab)
    by_cases he : (a,b)=(j,i)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp [realVar,imagVar,reCoord,imCoord,hn]
      try rw [← C_mul,← C_add]
      norm_num [div_mul_eq_mul_div,Complex.I_mul_I]
    · simp [realVar,imagVar,reCoord,imCoord,Subtype.ext_iff,he,hn]
  · subst b
    rw [hermitianEntry_diag,entryDiff_lower hij]
    have hn : ¬(a=i ∧ a=j) := fun h => hij.ne (h.2.symm.trans h.1)
    simp [diagVar,reCoord,imCoord,hn]
  · rw [hermitianEntry_lower hab,entryDiff_lower hij]
    by_cases he : (b,a)=(j,i)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp [realVar,imagVar,reCoord,imCoord]
      rw [← C_mul,← map_neg,← C_add,← C_1]
      congr 1
      norm_num [div_mul_eq_mul_div,Complex.I_mul_I]
    · have he' : ¬(a=i ∧ b=j) := fun h => he (Prod.ext h.2 h.1)
      simp [realVar,imagVar,reCoord,imCoord,Subtype.ext_iff,he,he']

end

#print axioms wick_transposed_entry
#print axioms entryDiff_entry

end KontsevichExternal
