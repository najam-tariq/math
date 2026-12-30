import NT.MathematicalPhysics.ExternalPotentials.CutJoin
import NT.Shared.KontsevichIntegrals.Coordinates

namespace KontsevichExternal

open KontsevichPotential MvPolynomial Matrix MeasureTheory
open scoped BigOperators NNReal

noncomputable section

/-- Enumerate trace occurrences without identifying equal powers. -/
def occurrences : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | b::l => (b,l) :: (occurrences l).map (fun q => (q.1,b::q.2))

theorem occurrences_dimensions {l : List ℕ} {b : ℕ} {r : List ℕ}
    (h : (b,r) ∈ occurrences l) : l.sum=b+r.sum ∧ l.length=r.length+1 := by
  induction l generalizing b r with
  | nil => simp [occurrences] at h
  | cons a l ih =>
    simp only [occurrences,List.mem_cons,List.mem_map] at h
    rcases h with h | ⟨⟨d,s⟩,hs,he⟩
    · rcases Prod.mk.inj h with ⟨rfl,rfl⟩
      simp
    · rcases Prod.mk.inj he with ⟨rfl,rfl⟩
      obtain ⟨h₁,h₂⟩ := ih hs
      simp only [List.sum_cons,List.length_cons]
      omega

theorem joinWord_eq_occurrences (n m : ℕ) (l : List ℕ) :
    joinWord n m l =
      ((occurrences l).map (fun q => (q.1:ℂ) • traceProduct n ((m+q.1-1)::q.2))).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [joinWord,occurrences,List.map_cons,List.sum_cons,List.map_map,traceProduct_cons,ih,← List.sum_map_mul_left]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro q _
    simp only [Function.comp_apply,mul_smul_comm,traceProduct_cons]
    congr 1
    ring

def traceMoment (n : ℕ) (l : List ℕ) : ℂ :=
  wick (unitVariance n) (traceProduct n l)

@[simp] theorem traceMoment_nil (n : ℕ) : traceMoment n []=1 := by simp [traceMoment]

theorem traceMoment_zero_cons (n : ℕ) (l : List ℕ) :
    traceMoment n (0::l)=(n:ℂ)*traceMoment n l := by
  rw [traceMoment,traceProduct_cons,tracePower_zero,← smul_eq_C_mul,map_smul,smul_eq_mul]
  rfl

theorem traceMoment_recurrence (n m : ℕ) (l : List ℕ) :
    traceMoment n ((m+1)::l) =
      (∑ a ∈ Finset.range m, traceMoment n (a::(m-1-a)::l)) +
      ((occurrences l).map (fun q => (q.1:ℂ)*traceMoment n ((m+q.1-1)::q.2))).sum := by
  simp only [traceMoment,wick_traceWord_recurrence,map_add,traceCut,map_sum,
    joinWord_eq_occurrences,map_list_sum,List.map_map]
  apply congrArg₂ (fun x y : ℂ => x+y)
  · apply Finset.sum_congr rfl
    intro a _
    simp only [traceProduct_cons,mul_assoc]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro q _
    simp only [Function.comp_apply,map_smul,smul_eq_mul]

/-- A simple, reusable evaluator for cut-and-join words. Fuel is justified
below by total degree plus the number of trace occurrences. -/
def traceEval (z : ℂ) : ℕ → List ℕ → ℂ
  | 0, _ => 0
  | _+1, [] => 1
  | k+1, 0::l => z*traceEval z k l
  | k+1, (m+1)::l =>
      (∑ a ∈ Finset.range m, traceEval z k (a::(m-1-a)::l)) +
      ((occurrences l).map (fun q => (q.1:ℂ)*traceEval z k ((m+q.1-1)::q.2))).sum

theorem traceEval_sound (n fuel : ℕ) (l : List ℕ) (h : l.sum+l.length < fuel) :
    traceEval n fuel l=traceMoment n l := by
  induction fuel generalizing l with
  | zero => omega
  | succ fuel ih =>
    cases l with
    | nil => simp [traceEval]
    | cons m l =>
      cases m with
      | zero =>
        rw [traceEval,traceMoment_zero_cons,ih]
        simp at h
        omega
      | succ m =>
        rw [traceEval,traceMoment_recurrence]
        congr 1
        · apply Finset.sum_congr rfl
          intro a ha
          have hl := Finset.mem_range.mp ha
          apply ih
          simp only [List.sum_cons,List.length_cons] at h ⊢
          omega
        · apply congrArg List.sum
          apply List.map_congr_left
          rintro ⟨b,r⟩ hr
          change (b:ℂ)*traceEval n fuel ((m+b-1)::r)=_
          rw [ih]
          have ⟨h₁,h₂⟩ := occurrences_dimensions hr
          simp only [List.sum_cons,List.length_cons] at h ⊢
          omega

theorem traceMoment_fifth (n : ℕ) : traceMoment n [5]=0 := by
  rw [← traceEval_sound n 7 [5] (by decide)]
  norm_num [traceEval,occurrences,Finset.sum_range_succ]

/-- The actual identity-precision Gaussian P₅² moment, as a polynomial
in matrix size. This evaluation replays the checked trace recursion. -/
theorem traceMoment_fifth_square (n : ℕ) :
    traceMoment n [5,5]=180*(n:ℂ)^5+600*(n:ℂ)^3+165*n := by
  rw [← traceEval_sound n 13 [5,5] (by decide)]
  norm_num [traceEval,occurrences,Finset.sum_range_succ]
  ring

theorem gaussian_fifth_trace_square (n : ℕ) :
    (∫ x : Coord n → ℝ, ((evaluatedHermitian n x)^5).trace^2 ∂gaussianProduct (unitVariance n)) =
      180*(n:ℂ)^5+600*(n:ℂ)^3+165*n := by
  rw [← traceMoment_fifth_square,traceMoment,wick_eq_integral]
  have h (x : Coord n → ℝ) :
      eval (fun i => (x i:ℂ)) (tracePower n 5)=((evaluatedHermitian n x)^5).trace := by
    rw [tracePower,AddMonoidHom.map_trace]
    change ((eval _).mapMatrix ((hermitianPoly n)^5)).trace=_
    rw [map_pow]
    rfl
  simp [h,pow_two]

end

#print axioms traceEval_sound
#print axioms traceMoment_fifth_square
#print axioms gaussian_fifth_trace_square

end KontsevichExternal
