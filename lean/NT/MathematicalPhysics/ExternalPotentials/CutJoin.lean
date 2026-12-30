import NT.MathematicalPhysics.ExternalPotentials.TraceDerivative

namespace KontsevichExternal

open KontsevichPotential MvPolynomial Matrix
open scoped Matrix BigOperators

noncomputable section

variable {n : ℕ}

def traceCut (m : ℕ) (q : Poly (Coord n)) : Poly (Coord n) :=
  ∑ a ∈ Finset.range m, tracePower n a * tracePower n (m-1-a) * q

def traceJoin (m : ℕ) (q : Poly (Coord n)) : Poly (Coord n) :=
  ∑ i : Fin n, ∑ j : Fin n, ((hermitianPoly n)^m) j i * entryDiff j i q

theorem traceCut_eq (m : ℕ) (q : Poly (Coord n)) :
    (∑ i : Fin n, ∑ j : Fin n, entryDiff j i (((hermitianPoly n)^m) j i)*q)=traceCut m q := by
  let H := hermitianPoly n
  change (∑ i : Fin n, ∑ j : Fin n, entryDiff j i ((H^m) j i)*q)=traceCut m q
  have hh (i j : Fin n) : entryDiff j i ((H^m) j i) =
      ∑ a ∈ Finset.range m, (H^a) j j * (H^(m-1-a)) i i :=
    entryDiff_power_apply j i j i m
  simp only [hh,Finset.sum_mul,traceCut]
  calc
    _ = ∑ i : Fin n, ∑ a ∈ Finset.range m, ∑ j : Fin n,
        (H^a) j j * (H^(m-1-a)) i i * q := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ a ∈ Finset.range m, ∑ i : Fin n, ∑ j : Fin n,
        (H^a) j j * (H^(m-1-a)) i i * q := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [tracePower,Matrix.trace,Matrix.diag_apply,Finset.sum_mul,Finset.mul_sum]
      rfl

theorem traceJoin_one (m : ℕ) : traceJoin m (1 : Poly (Coord n))=0 := by
  simp [traceJoin,entryDiff_one]

theorem traceJoin_mul (m : ℕ) (q r : Poly (Coord n)) :
    traceJoin m (q*r)=traceJoin m q*r+q*traceJoin m r := by
  simp only [traceJoin,entryDiff_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem traceJoin_trace (m b : ℕ) :
    traceJoin m (tracePower n b)=(b:ℂ) • tracePower n (m+b-1) := by
  let H := hermitianPoly n
  have he (i j : Fin n) : entryDiff j i (tracePower n b)=(b:ℂ) • (H^(b-1)) i j :=
    entryDiff_tracePower j i b
  simp only [traceJoin,he,smul_eq_C_mul]
  change (∑ i : Fin n, ∑ j : Fin n, (H^m) j i*(C (b:ℂ)*(H^(b-1)) i j)) =
    C (b:ℂ) * (H^(m+b-1)).trace
  have htr : (∑ j : Fin n, ∑ i : Fin n, (H^m) j i*(H^(b-1)) i j)=
      Matrix.trace (H^m*H^(b-1)) := rfl
  calc
    _ = C (b:ℂ)*(∑ j : Fin n, ∑ i : Fin n, (H^m) j i*(H^(b-1)) i j) := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [htr,← pow_add]
      by_cases hb : b=0
      · simp [hb]
      · rw [show m+(b-1)=m+b-1 by omega]

theorem wick_trace_cut_join (m : ℕ) (q : Poly (Coord n)) :
    wick (unitVariance n) (tracePower n (m+1)*q) =
      wick (unitVariance n) (traceCut m q+traceJoin m q) := by
  let H := hermitianPoly n
  have he : wick (unitVariance n) (tracePower n (m+1)*q) =
      wick (unitVariance n) (∑ i : Fin n, ∑ j : Fin n,
        entryDiff j i ((H^m) j i*q)) := by
    simp only [tracePower,pow_succ',Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
      Finset.sum_mul,map_sum,mul_assoc,hermitianPoly,Matrix.of_apply,wick_transposed_entry,H]
  rw [he]
  simp only [entryDiff_mul,Finset.sum_add_distrib]
  rw [traceCut_eq]
  rfl

/-- A list retains the identity of each occurrence of a trace; identical
powers still contribute separate join terms. -/
def traceProduct (n : ℕ) (l : List ℕ) : Poly (Coord n) :=
  (l.map (tracePower n)).prod

@[simp] theorem traceProduct_nil (n : ℕ) : traceProduct n []=1 := rfl
@[simp] theorem traceProduct_cons (n r : ℕ) (l : List ℕ) :
    traceProduct n (r::l)=tracePower n r*traceProduct n l := rfl

/-- Sum over joins with each occurrence of another trace in the list. -/
def joinWord (n m : ℕ) : List ℕ → Poly (Coord n)
  | [] => 0
  | b::l => (b:ℂ) • (tracePower n (m+b-1)*traceProduct n l)+tracePower n b*joinWord n m l

theorem traceJoin_traceProduct (n m : ℕ) (l : List ℕ) :
    traceJoin m (traceProduct n l)=joinWord n m l := by
  induction l with
  | nil => simp [joinWord,traceJoin_one]
  | cons b l ih =>
    rw [traceProduct_cons,traceJoin_mul,traceJoin_trace,ih,joinWord,smul_mul_assoc]

/-- Actual trace-moment recurrence: the first sum cuts the first cyclic
trace and the second joins it to one of the other trace occurrences. -/
theorem wick_traceWord_recurrence (n m : ℕ) (l : List ℕ) :
    wick (unitVariance n) (traceProduct n ((m+1)::l)) =
      wick (unitVariance n) (traceCut m (traceProduct n l)+joinWord n m l) := by
  rw [traceProduct_cons,wick_trace_cut_join,traceJoin_traceProduct]

end

#print axioms wick_trace_cut_join
#print axioms wick_traceWord_recurrence

end KontsevichExternal
