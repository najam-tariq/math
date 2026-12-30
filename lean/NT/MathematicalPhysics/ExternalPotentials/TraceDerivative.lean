import NT.MathematicalPhysics.ExternalPotentials.EntryWick

namespace KontsevichExternal

open KontsevichPotential MvPolynomial Matrix
open scoped Matrix BigOperators

noncomputable section

variable {n : ℕ}

abbrev PolynomialMatrix (n : ℕ) := Matrix (Fin n) (Fin n) (Poly (Coord n))

def tracePower (n r : ℕ) : Poly (Coord n) := ((hermitianPoly n)^r).trace

@[simp] theorem tracePower_zero (n : ℕ) : tracePower n 0 = C (n:ℂ) := by
  simp [tracePower,Matrix.trace_one]

def matrixDiff (i j : Fin n) (M : PolynomialMatrix n) : PolynomialMatrix n :=
  M.map (entryDiff i j)

@[simp] theorem matrixDiff_apply (i j : Fin n) (M : PolynomialMatrix n) (a b : Fin n) :
    matrixDiff i j M a b=entryDiff i j (M a b) := rfl

theorem matrixDiff_mul (i j : Fin n) (A B : PolynomialMatrix n) :
    matrixDiff i j (A*B)=matrixDiff i j A*B+A*matrixDiff i j B := by
  apply Matrix.ext
  intro a b
  simp only [matrixDiff_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,entryDiff_mul,
    Finset.sum_add_distrib]

theorem matrixDiff_hermitian (i j : Fin n) :
    matrixDiff i j (hermitianPoly n)=Matrix.single i j 1 := by
  apply Matrix.ext
  intro a b
  simp [hermitianPoly,entryDiff_entry,Matrix.single_apply,eq_comm]

theorem matrixDiff_one (i j : Fin n) : matrixDiff i j (1 : PolynomialMatrix n)=0 := by
  apply Matrix.ext
  intro a b
  by_cases h : a=b <;> simp [h,entryDiff_one]

theorem matrixDiff_pow (i j : Fin n) (m : ℕ) :
    matrixDiff i j ((hermitianPoly n)^m) =
      ∑ a ∈ Finset.range m, (hermitianPoly n)^a * Matrix.single i j 1 *
        (hermitianPoly n)^(m-1-a) := by
  let H := hermitianPoly n
  change matrixDiff i j (H^m)=_
  induction m with
  | zero => simp [matrixDiff_one]
  | succ m ih =>
    have he : matrixDiff i j H=Matrix.single i j 1 := matrixDiff_hermitian i j
    rw [pow_succ,matrixDiff_mul,ih,he,Finset.sum_mul]
    rw [Finset.sum_range_succ]
    have hlast : m.succ-1-m=0 := by omega
    simp only [hlast,pow_zero,mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    have hn : a < m := Finset.mem_range.mp ha
    have hsub : m.succ-1-a=(m-1-a)+1 := by omega
    rw [hsub,pow_succ,Matrix.mul_assoc]

private theorem sandwich_single (A B : PolynomialMatrix n) (i j a b : Fin n) :
    (A*Matrix.single i j (1:Poly (Coord n))*B : PolynomialMatrix n) a b=A a i*B j b := by
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [Matrix.mul_single_apply_of_ne (1:Poly (Coord n)) i j a l hl A]
  · simp

theorem entryDiff_power_apply (i j a b : Fin n) (m : ℕ) :
    entryDiff i j (((hermitianPoly n)^m) a b) =
      ∑ q ∈ Finset.range m, ((hermitianPoly n)^q) a i * ((hermitianPoly n)^(m-1-q)) j b := by
  rw [← matrixDiff_apply,matrixDiff_pow]
  simp only [Matrix.sum_apply,sandwich_single]

theorem entryDiff_tracePower (i j : Fin n) (m : ℕ) :
    entryDiff i j (tracePower n m) =
      (m:ℂ) • ((hermitianPoly n)^(m-1) : PolynomialMatrix n) j i := by
  unfold tracePower
  have he : entryDiff i j (Matrix.trace (hermitianPoly n ^ m)) =
      Matrix.trace (matrixDiff i j (hermitianPoly n ^ m)) := by
    simp [Matrix.trace,map_sum]
  rw [he,matrixDiff_pow,Matrix.trace_sum]
  calc
    _ = ∑ _q ∈ Finset.range m, ((hermitianPoly n)^(m-1) : PolynomialMatrix n) j i := by
      apply Finset.sum_congr rfl
      intro q hq
      have hn : q≤m-1 := by have := Finset.mem_range.mp hq; omega
      rw [Matrix.trace_mul_cycle,← pow_add,Nat.sub_add_cancel hn,Matrix.trace_mul_single]
      simp
    _ = _ := by simp [nsmul_eq_mul,smul_eq_C_mul]

end

#print axioms entryDiff_power_apply
#print axioms entryDiff_tracePower

end KontsevichExternal
