import NT.StatisticsAndLearning.LeastAngleRegression.Optimality
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace LastLasso

open Finset
open scoped BigOperators Matrix

noncomputable section

abbrev Four := Fin 4 → ℝ

def center : Four := ![3,2,1,14/5]

def Near (t : Four) : Prop := ∀ i, |t i-center i|<1/100

structure LocalBounds (t : Four) : Prop where
  l₁ : (299:ℝ)/100<t 0
  u₁ : t 0<(301:ℝ)/100
  l₂ : (199:ℝ)/100<t 1
  u₂ : t 1<(201:ℝ)/100
  l₃ : (99:ℝ)/100<t 2
  u₃ : t 2<(101:ℝ)/100
  l₄ : (279:ℝ)/100<t 3
  u₄ : t 3<(281:ℝ)/100

theorem localBounds {t : Four} (h : Near t) : LocalBounds t := by
  have h0 := abs_lt.mp (h 0)
  have h1 := abs_lt.mp (h 1)
  have h2 := abs_lt.mp (h 2)
  have h3 := abs_lt.mp (h 3)
  change -(1/100:ℝ)<t 2-1 ∧ t 2-1<1/100 at h2
  change -(1/100:ℝ)<t 3-14/5 ∧ t 3-14/5<1/100 at h3
  norm_num [center] at h0 h1
  constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

def q (t : Four) : ℝ := t 3-(3/5:ℝ)*t 0-(3/5:ℝ)*t 1-(1/5:ℝ)*t 2
def qp (t : Four) : ℝ := t 3-(3/5:ℝ)*t 0-(3/5:ℝ)*t 1

def knotMinus (t : Four) : ℝ := -q t/(12/5:ℝ)
def knotPlus (t : Four) : ℝ := -q t/(2/5:ℝ)
def knotC (t : Four) : ℝ := (3/4:ℝ)*t 2+(1/4:ℝ)*knotPlus t
def knotE (t : Four) : ℝ := (7/10:ℝ)*t 1-(3/2:ℝ)*qp t

/-- The exact Gram action of the four unit columns. -/
def gramMul (b : Four) : Four := ![
  b 0+(3/5:ℝ)*b 3, b 1+(3/5:ℝ)*b 3, b 2+(1/5:ℝ)*b 3,
  (3/5:ℝ)*b 0+(3/5:ℝ)*b 1+(1/5:ℝ)*b 2+b 3]

def GramKKT (t : Four) (lam : ℝ) (b : Four) : Prop :=
  ∀ i, KKTCoord lam (b i) (t i-gramMul b i)

def fullB4 (t : Four) (lam sgn : ℝ) : ℝ := (25/6:ℝ)*(q t+((7/5:ℝ)-sgn)*lam)

def fullFit (t : Four) (lam sgn : ℝ) : Four :=
  let z := fullB4 t lam sgn
  ![t 0-lam-(3/5:ℝ)*z,t 1-lam-(3/5:ℝ)*z,t 2-lam-(1/5:ℝ)*z,z]

def fit123 (t : Four) (lam : ℝ) : Four := ![t 0-lam,t 1-lam,t 2-lam,0]

def b4_124 (t : Four) (lam : ℝ) : ℝ := (25/7:ℝ)*qp t+(5/7:ℝ)*lam

def fit124 (t : Four) (lam : ℝ) : Four :=
  let z := b4_124 t lam
  ![t 0-lam-(3/5:ℝ)*z,t 1-lam-(3/5:ℝ)*z,0,z]

theorem fullFit_residual (t : Four) (lam sgn : ℝ) :
    (fun i => t i-gramMul (fullFit t lam sgn) i)=
      (![lam,lam,lam,sgn*lam]:Four) := by
  funext i
  fin_cases i <;> simp [gramMul,fullFit,fullB4,q] <;> ring

theorem fit123_residual (t : Four) (lam : ℝ) :
    (fun i => t i-gramMul (fit123 t lam) i)=
      (![lam,lam,lam,q t+(7/5:ℝ)*lam]:Four) := by
  funext i
  fin_cases i <;> simp [gramMul,fit123,q] <;> ring

theorem fit124_residual (t : Four) (lam : ℝ) :
    (fun i => t i-gramMul (fit124 t lam) i)=
      (![lam,lam,t 2-(1/5:ℝ)*b4_124 t lam,lam]:Four) := by
  funext i
  fin_cases i <;> simp [gramMul,fit124,b4_124,qp] <;> ring

private theorem kkt_of_nonneg {lam b : ℝ} (h : 0≤lam) (hb : 0≤b) : KKTCoord lam b lam := by
  refine ⟨fun _ => rfl,fun hb' => (not_lt_of_ge hb hb').elim,fun _ => ?_⟩
  rw [abs_of_nonneg h]

private theorem kkt_of_nonpos {lam b : ℝ} (h : 0≤lam) (hb : b≤0) : KKTCoord lam b (-lam) := by
  refine ⟨fun hb' => (not_le_of_gt hb' hb).elim,fun _ => rfl,fun _ => ?_⟩
  rw [abs_neg,abs_of_nonneg h]

private theorem kkt_of_zero {lam r : ℝ} (h : |r|≤lam) : KKTCoord lam 0 r := by
  simp [KKTCoord,h]

theorem fullNegative_kkt (t : Four) (lam : ℝ) (hl : 0≤lam)
    (h : ∀ i : Fin 3, 0≤fullFit t lam (-1) (Fin.castSucc i))
    (h4 : fullB4 t lam (-1)≤0) :
    GramKKT t lam (fullFit t lam (-1)) := by
  intro i
  change KKTCoord lam _ ((fun j => t j-gramMul (fullFit t lam (-1)) j) i)
  rw [fullFit_residual]
  fin_cases i
  · exact kkt_of_nonneg hl (h 0)
  · exact kkt_of_nonneg hl (h 1)
  · exact kkt_of_nonneg hl (h 2)
  · simpa [fullFit] using kkt_of_nonpos hl h4

theorem fullPositive_kkt (t : Four) (lam : ℝ) (hl : 0≤lam)
    (h : ∀ i : Fin 3, 0≤fullFit t lam 1 (Fin.castSucc i))
    (h4 : 0≤fullB4 t lam 1) :
    GramKKT t lam (fullFit t lam 1) := by
  intro i
  change KKTCoord lam _ ((fun j => t j-gramMul (fullFit t lam 1) j) i)
  rw [fullFit_residual]
  fin_cases i
  · exact kkt_of_nonneg hl (h 0)
  · exact kkt_of_nonneg hl (h 1)
  · exact kkt_of_nonneg hl (h 2)
  · simpa [fullFit] using kkt_of_nonneg hl h4

theorem fit123_kkt (t : Four) (lam : ℝ) (hl : 0≤lam)
    (h : ∀ i : Fin 3, 0≤t (Fin.castSucc i)-lam)
    (h4 : |q t+(7/5:ℝ)*lam|≤lam) :
    GramKKT t lam (fit123 t lam) := by
  intro i
  change KKTCoord lam _ ((fun j => t j-gramMul (fit123 t lam) j) i)
  rw [fit123_residual]
  fin_cases i
  · exact kkt_of_nonneg hl (h 0)
  · exact kkt_of_nonneg hl (h 1)
  · exact kkt_of_nonneg hl (h 2)
  · simpa [fit123] using kkt_of_zero h4

theorem fit124_kkt (t : Four) (lam : ℝ) (hl : 0≤lam)
    (h1 : 0≤fit124 t lam 0) (h2 : 0≤fit124 t lam 1) (h4 : 0≤b4_124 t lam)
    (h3 : |t 2-(1/5:ℝ)*b4_124 t lam|≤lam) :
    GramKKT t lam (fit124 t lam) := by
  intro i
  change KKTCoord lam _ ((fun j => t j-gramMul (fit124 t lam) j) i)
  rw [fit124_residual]
  fin_cases i
  · exact kkt_of_nonneg hl h1
  · exact kkt_of_nonneg hl h2
  · simpa [fit124] using kkt_of_zero h3
  · exact kkt_of_nonneg hl h4

def active (b : Four) : Finset (Fin 4) := univ.filter (fun i => b i≠0)

def modelSize (b : Four) : ℕ := (active b).card

theorem size_ge_three {b : Four} {i j k : Fin 4} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hi : b i≠0) (hj : b j≠0) (hk : b k≠0) : 3≤modelSize b := by
  have hsub : ({i,j,k}:Finset (Fin 4)) ⊆ active b := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · simp [active,hi]
    · simp [active,hj]
    · simp [active,hk]
  have h := Finset.card_le_card hsub
  have hh : ({i,j,k} : Finset (Fin 4)).card=3 := by
    rw [Finset.card_insert_of_notMem (by simp [hij,hik]),Finset.card_insert_of_notMem (by simp [hjk])]
    simp
  simpa [hh,modelSize] using h

theorem size_two_of_two {b : Four} {i j : Fin 4} (hij : i≠j)
    (h : ∀ k, b k≠0 ↔ k=i ∨ k=j) : modelSize b=2 := by
  have he : active b={i,j} := by
    ext k
    simp [active,h]
  unfold modelSize
  rw [he,Finset.card_insert_of_notMem (by simp [hij])]
  simp

#print axioms fullFit_residual
#print axioms fit124_kkt

end
end LastLasso
