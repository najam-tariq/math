module

public import Witness.LogScreen
public import Witness.TableCertificate

@[expose] public section

open Real
namespace HS.AlmostSimple

inductive ExceptionalFamily where
  | suzuki | ree | g2 | d4Twisted | f4Twisted | f4 | e6 | e6Twisted | e7 | e8
  deriving DecidableEq, Repr

open ExceptionalFamily

def ExceptionalFamily.C : ExceptionalFamily → ℕ
  | suzuki => 4 | ree => 5 | g2 => 11 | d4Twisted => 12 | f4Twisted => 9
  | f4 => 19 | e6 => 27 | e6Twisted => 25 | e7 => 50 | e8 => 166

def ExceptionalFamily.r : ExceptionalFamily → ℕ
  | suzuki => 6 | ree => 8 | g2 => 14 | d4Twisted => 29 | f4Twisted => 28
  | f4 => 52 | e6 => 78 | e6Twisted => 82 | e7 => 133 | e8 => 248

def ExceptionalFamily.c : ExceptionalFamily → ℕ
  | suzuki | ree | f4Twisted | f4 => 1
  | g2 | e8 => 2 | d4Twisted => 3 | e6 | e6Twisted => 6 | e7 => 4

def ExceptionalFamily.a : ExceptionalFamily → ℕ
  | suzuki => 2 | ree => 3 | g2 => 5 | d4Twisted => 9 | f4Twisted => 10
  | f4 => 15 | e6 => 16 | e6Twisted => 16 | e7 => 20 | e8 => 30

def ExceptionalFamily.specialBase : ExceptionalFamily → ℕ
  | suzuki | f4Twisted => 2 | ree => 3 | _ => 0

def ExceptionalFamily.indexLower (e : ExceptionalFamily) (q : ℕ) : ℕ :=
  if e = g2 ∧ q = 3 then 351
  else if e = g2 ∧ q = 4 then 416
  else q^e.a

/-- Quantitative bounds used in the finite screen; values 4 and 6
use the exact small maxima rather than the square-root overestimate. -/
def outerFourCap (t : ℕ) : ℕ :=
  if t=4 then 7 else if t=6 then 8 else 8*t.sqrt

theorem quotientMassBound_le_outerFourCap (t : ℕ) :
    quotientMassBound t  ≤  (outerFourCap t:ℚ)/4 := by
  by_cases h : t=4
  · subst t; decide +kernel
  by_cases h' : t=6
  · subst t; decide +kernel
  simp only [outerFourCap, if_neg h, if_neg h', Nat.cast_mul, Nat.cast_ofNat]
  have he : 8*(t.sqrt:ℚ)/4=2*(t.sqrt:ℚ) := by ring
  rw [he]
  exact quotientMassBound_le_twice_natSqrt t

def smallExceptionalValid (e : ExceptionalFamily) (q f : ℕ) : Prop :=
  (e=g2 → 3 ≤ q) ∧
  (e.specialBase≠0 → 3 ≤ f ∧ f%2=1 ∧ q=e.specialBase^f) ∧
  (e=suzuki → q≠8)

instance (e : ExceptionalFamily) (q f : ℕ) : Decidable (smallExceptionalValid e q f) := by
  unfold smallExceptionalValid
  infer_instance

/-- A lower field size in the dyadic bucket, not a sample of the actual fields. -/
def exceptionalBucketLow (e : ExceptionalFamily) (k f : ℕ) : ℕ :=
  if e.specialBase≠0 then e.specialBase^f
  else max (if e=g2 then 3 else 2) (max (2^f) (2^(k-1)+1))

def exceptionalBucketValid (e : ExceptionalFamily) (k f : ℕ) : Prop :=
  f ≤ k ∧ smallExceptionalValid e (exceptionalBucketLow e k f) f ∧
    (e.specialBase≠0 → Nat.clog 2 (exceptionalBucketLow e k f)=k ∧ exceptionalBucketLow e k f<4096)

instance (e : ExceptionalFamily) (k f : ℕ) : Decidable (exceptionalBucketValid e k f) := by
  unfold exceptionalBucketValid
  infer_instance

def exceptionalB (e : ExceptionalFamily) (k : ℕ) : ℕ :=
  ((List.range 32).find? (fun b => decide (3^b*(e.r*k)  ≤  8^b))).getD 32

def exceptionalCheck (e : ExceptionalFamily) (k f : ℕ) : Prop :=
  exceptionalBucketValid e k f →
    3^(exceptionalB e k)*(e.r*k)  ≤  8^(exceptionalB e k) ∧
    3*(e.C+Nat.clog 2 k)*exceptionalB e k * outerFourCap (e.c*f) <
      4*e.indexLower (exceptionalBucketLow e k f)

instance (e : ExceptionalFamily) (k f : ℕ) : Decidable (exceptionalCheck e k f) := by
  unfold exceptionalCheck
  infer_instance

def exceptionalChecks (e : ExceptionalFamily) : Bool :=
  (List.range 12).all fun k =>
    (List.range 12).all fun f => decide (exceptionalCheck e (k+1) (f+1))

/-- Finite certificate for all valid small exceptional-field buckets,
using only integer arithmetic and kernel reduction. -/
theorem exceptionalBuckets_verified (e : ExceptionalFamily) {k f : ℕ}
    (hk : 1 ≤ k) (hk' : k ≤ 12) (hf : 1 ≤ f) (hf' : f ≤ 12) :
    exceptionalCheck e k f := by
  have h : exceptionalChecks e = true := by
    cases e <;> decide +kernel
  unfold exceptionalChecks at h
  have h1 := List.all_eq_true.mp h (k-1) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (f-1) (List.mem_range.mpr (by omega))
  have htest := of_decide_eq_true h2
  rwa [show k-1+1=k by omega, show f-1+1=f by omega] at htest

theorem exceptionalIndex_mono (e : ExceptionalFamily) {a b : ℕ}
    (hab : a ≤ b) (ha : e=g2 → 3 ≤ a) : e.indexLower a  ≤  e.indexLower b := by
  by_cases he : e=g2
  · subst e
    have h3 := ha rfl
    have hTail (n : ℕ) (hn : 5 ≤ n) : g2.indexLower n = n^5 := by
      have h3' : n ≠ 3 := by omega
      have h4' : n ≠ 4 := by omega
      simp [ExceptionalFamily.indexLower, ExceptionalFamily.a, h3',h4']
    by_cases hb : b<5
    · have ha5 : a<5 := hab.trans_lt hb
      interval_cases a <;> interval_cases b <;> decide +kernel
    · rw [hTail b (by omega)]
      by_cases ha' : a<5
      · have h : g2.indexLower a ≤ (5:ℕ)^5 := by
          interval_cases a <;> decide +kernel
        exact h.trans (Nat.pow_le_pow_left (by omega : 5≤b) 5)
      · rw [hTail a (by omega)]
        exact Nat.pow_le_pow_left hab _
  · simp [ExceptionalFamily.indexLower,he,Nat.pow_le_pow_left hab]

/-- Check the exceptional small-field screen from its stated cited inputs.
The Suzuki field of order eight uses the separate divisor-tail check. -/
theorem smallExceptional_screen (e : ExceptionalFamily) (q f : ℕ)
    (hq : 2 ≤ q) (hq' : q<4096) (hf : 1 ≤ f) (hPow : 2^f ≤ q)
    (hValid : smallExceptionalValid e q f) {order t : ℕ}
    (hOrder : 1<order) (hSize : order ≤ q^e.r) (hOuter : t=e.c*f)
    {j : ℝ}
    (hj : j  ≤  3*(e.C+Nat.clog 2 (Nat.clog 2 q))*log (log (order:ℝ)) / (e.indexLower q:ℝ)) :
    j*(quotientMassBound t:ℝ)<1 := by
  let k := Nat.clog 2 q
  let l := exceptionalBucketLow e k f
  have hk0 : 0<k := Nat.clog_pos (by decide) (by omega)
  have hk12 : k ≤ 12 := (Nat.clog_le_iff_le_pow (by decide : (1:ℕ)<2)).mpr (by omega)
  have hfk : f ≤ k := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp
    (hPow.trans (Nat.le_pow_clog (by decide) _))
  have hkq : 2^(k-1)+1 ≤ q := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hql : l ≤ q := by
    by_cases he : e.specialBase≠0
    · exact ((if_pos he : l=e.specialBase^f).trans (hValid.2.1 he).2.2.symm).le
    · simp only [l,exceptionalBucketLow,if_neg he]
      have hL : (if e=g2 then 3 else 2) ≤ q := by
        split_ifs with hg
        · exact hValid.1 hg
        · exact hq
      exact max_le hL (max_le hPow hkq)
  have hGV : exceptionalBucketValid e k f := by
    refine ⟨hfk,⟨?_, ?_, ?_⟩,?_⟩
    · intro hg
      subst e
      simp [exceptionalBucketLow,ExceptionalFamily.specialBase]
    · intro he
      have ht := hValid.2.1 he
      have heq : l=e.specialBase^f := if_pos he
      exact ⟨ht.1,ht.2.1,heq⟩
    · intro hS
      have he : e.specialBase≠0 := by simp [hS, ExceptionalFamily.specialBase]
      have heq : l=q := (if_pos he : l=e.specialBase^f).trans (hValid.2.1 he).2.2.symm
      change l ≠ 8
      rw [heq]
      exact hValid.2.2 hS
    · intro he
      have heq : l=q := (if_pos he : l=e.specialBase^f).trans (hValid.2.1 he).2.2.symm
      change Nat.clog 2 l=k ∧ l<4096
      rw [heq]
      exact ⟨rfl,hq'⟩
  obtain ⟨hLog,hFin⟩ := exceptionalBuckets_verified e hk0 hk12 hf (hfk.trans hk12) hGV
  let b := exceptionalB e k
  have hm : e.indexLower l ≤ e.indexLower q := exceptionalIndex_mono e hql hGV.2.1.1
  have hNum : 3*(e.C+Nat.clog 2 k)*b*outerFourCap (e.c*f)<4*e.indexLower q :=
    hFin.trans_le (Nat.mul_le_mul_left 4 hm)
  have hDen : (0:ℝ)<e.indexLower q := by
    have hm0 : 0<e.indexLower q := by omega
    exact_mod_cast hm0
  have hL : log (log (order:ℝ)) ≤ b := log_log_le_of_order_screen
    (by exact_mod_cast hOrder) (by omega : 1<q) (by exact_mod_cast hSize) hLog
  have hj' : j  ≤  3*(e.C+Nat.clog 2 k)*b/(e.indexLower q:ℝ) :=
    hj.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) hDen.le)
  have hQ : 0 ≤ quotientMassBound t := by
    by_cases hz : t=0
    · simp [hz,quotientMassBound]
    · have h := divisorSum_le_mul_bound hz (u := 1) Nat.one_pos
      exact (show 0 ≤ divisorSum t 1 from Nat.cast_nonneg _).trans (by simpa using h)
  have hU : (quotientMassBound t:ℝ)  ≤  (outerFourCap (e.c*f):ℝ)/4 := by
    rw [← hOuter]
    have h : (quotientMassBound t:ℝ) ≤ (((outerFourCap t:ℚ)/4):ℝ) := by
      exact_mod_cast quotientMassBound_le_outerFourCap t
    push_cast at h
    exact h
  refine ((mul_le_mul_of_nonneg_right hj' (by exact_mod_cast hQ)).trans
    (mul_le_mul_of_nonneg_left hU (by positivity))).trans_lt ?_
  have hn : (3:ℝ)*(e.C+Nat.clog 2 k)*b*outerFourCap (e.c*f)<4*e.indexLower q := by
    exact_mod_cast hNum
  have he : (3*(e.C+Nat.clog 2 k)*b/(e.indexLower q:ℝ))*((outerFourCap (e.c*f):ℝ)/4) =
      (3*(e.C+Nat.clog 2 k)*b*outerFourCap (e.c*f))/(4*(e.indexLower q:ℝ)) := by ring
  rw [he]
  exact (div_lt_one (by positivity)).mpr hn

theorem suzuki_eight_tail_screen :
    ((∑ d ∈ (29120:ℕ).divisors.filter (fun d => d*65  ≤  29120), (d:ℚ))/29120) *
      quotientMassBound 3 = 4087/21840 := by
  have hFac : (29120:ℕ).divisors=factorDivisors [(2,6),(5,1),(7,1),(13,1)] := by
    symm
    apply factorDivisors_correct
    intro pe hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> decide +kernel
  rw [hFac,← Nat.cast_sum]
  decide +kernel

#print axioms exceptionalBuckets_verified
#print axioms smallExceptional_screen
#print axioms suzuki_eight_tail_screen

end HS.AlmostSimple
