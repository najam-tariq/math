import NT.StatisticsAndLearning.Interpolation.Occupancy

namespace EMC

open Finset
open scoped BigOperators

noncomputable section

def credit (x : ℝ) : ℝ := if 0<x then 1 else if x<0 then 0 else 1/2

theorem credit_nonneg (x : ℝ) : 0≤credit x := by
  by_cases h : 0<x <;> by_cases h' : x<0 <;> norm_num [credit,h,h']
theorem credit_le_one (x : ℝ) : credit x≤1 := by
  by_cases h : 0<x <;> by_cases h' : x<0 <;> norm_num [credit,h,h']

theorem credit_neg (x : ℝ) : credit (-x)=1-credit x := by
  unfold credit
  by_cases hp : 0<x
  · simp [hp,not_lt_of_ge hp.le, not_lt_of_ge (neg_nonpos.mpr hp.le)]
  · by_cases hn : x<0
    · simp [hn,hp,neg_pos.mpr hn]
    · have he : x=0 := by linarith
      rw [he]; norm_num

theorem credit_mono : Monotone credit := by
  intro x y h
  unfold credit
  by_cases hx : 0<x
  · simp [hx,hx.trans_le h]
  · by_cases hy : y<0
    · have hxn := h.trans_lt hy
      simp [hx,hy,hxn,not_lt_of_ge hy.le]
    · by_cases hy' : 0<y
      · simp [hy',hx]; split <;> norm_num
      · by_cases hxn : x<0 <;> simp [hx,hy,hy',hxn]

def cleanCredit {k m : ℕ} (h : Fin m→ℝ) (c : Cell k) (a : Draw k m) : ℝ :=
  ind (relativePrediction c (relativeScore h a c)=true)

def mirrorCell (k : ℕ) : Cell k≃Cell k where
  toFun c := (!c.1,c.2)
  invFun c := (!c.1,c.2)
  left_inv c := by cases c; simp
  right_inv c := by cases c; simp

def mirrorDraw (k m : ℕ) : Draw k m≃Draw k m where
  toFun a i := (mirrorCell k (a i).1,(a i).2)
  invFun a i := (mirrorCell k (a i).1,(a i).2)
  left_inv a := by funext i; simp [mirrorCell]
  right_inv a := by funext i; simp [mirrorCell]

theorem score_mirror {k m : ℕ} (h : Fin m→ℝ) (a : Draw k m) (c : Cell k) :
    relativeScore h (mirrorDraw k m a) (mirrorCell k c) = relativeScore h a c := by
  apply sum_congr rfl
  intro i _
  change ind (mirrorCell k (a i).1=mirrorCell k c)*sgn (good (a i).2)*h i =
    ind ((a i).1=c)*sgn (good (a i).2)*h i
  simp only [ind,Equiv.apply_eq_iff_eq]

theorem mirror_credit {k m : ℕ} (h : Fin m→ℝ) (a : Draw k m) (c : Cell k) :
    cleanCredit h c a+cleanCredit h (mirrorCell k c) (mirrorDraw k m a)
      = 2*credit (relativeScore h a c) := by
  unfold cleanCredit
  rw [score_mirror]
  by_cases hp : 0<relativeScore h a c
  · norm_num [relativePrediction,credit,ind,hp]
  · by_cases hn : relativeScore h a c<0
    · simp [relativePrediction,credit,ind,hp,hn]
    · rcases c with ⟨b,i⟩
      cases b <;> norm_num [relativePrediction,credit,ind,mirrorCell,hp,hn]

theorem mean_clean {k m : ℕ} (h : Fin m→ℝ) :
    avg (fun c : Cell k=>avg (fun a : Draw k m=>cleanCredit h c a)) =
    avg (fun c : Cell k=>avg (fun a : Draw k m=>credit (relativeScore h a c))) := by
  have hmirror :
      avg (fun c : Cell k=>avg (fun a : Draw k m=>cleanCredit h (mirrorCell k c) (mirrorDraw k m a))) =
        avg (fun c : Cell k=>avg (fun a : Draw k m=>cleanCredit h c a)) := by
    have hi (c : Cell k) :
        avg (fun a : Draw k m=>cleanCredit h (mirrorCell k c) (mirrorDraw k m a)) =
          avg (cleanCredit h (mirrorCell k c)) :=
      avg_equiv (mirrorDraw k m) (cleanCredit h (mirrorCell k c))
    simp_rw [hi]
    exact avg_equiv (mirrorCell k) (fun c=>avg (cleanCredit h c))
  have he (c : Cell k) :
      avg (fun a : Draw k m=>cleanCredit h c a+cleanCredit h (mirrorCell k c) (mirrorDraw k m a)) =
        2*avg (fun a : Draw k m=>credit (relativeScore h a c)) := by
    simp_rw [mirror_credit,avg_mul]
  simp_rw [avg_add] at he
  have h := avg_eq he
  rw [avg_add,avg_mul,hmirror] at h
  linarith

def finiteTestRisk {k m : ℕ} (h : Fin m→ℝ) : ℝ :=
  avg (fun c : Cell k=> avg (fun a : Draw k m=>
    avg (fun b : Coins=>ind (relativePrediction c (relativeScore h a c)≠good b))))

def finiteGain {k m : ℕ} (h : Fin m→ℝ) : ℝ :=
  avg (fun c : Cell k=>avg (fun a : Draw k m=>credit (relativeScore h a c)))-1/2

theorem noise_loss (p : Bool) :
    avg (fun b : Coins=>ind (p≠good b))=3/4-(1/2)*ind (p=true) := by
  rw [avg_product]
  simp_rw [avg_bool]
  cases p <;> norm_num [good,ind]

theorem risk_gain {k m : ℕ} [NeZero k] (h : Fin m→ℝ) :
    finiteTestRisk (k:=k) h = 1/2-(1/2)*finiteGain (k:=k) h := by
  unfold finiteTestRisk finiteGain
  simp_rw [noise_loss,avg_sub,avg_const,avg_mul]
  change 3/4-1/2*avg (fun c : Cell k=>avg (fun a : Draw k m=>cleanCredit h c a))=_
  rw [mean_clean]
  ring

def fairScore {k m : ℕ} (h : Fin m→ℝ) (c : Cell k) (a : CellDraw k m) (q : CoinDraw m) : ℝ :=
  ∑ i, ind (a i=c)*sgn (q i).1*h i

def mirrorCoin (m : ℕ) : CoinDraw m≃CoinDraw m where
  toFun q i := (!(q i).1,(q i).2)
  invFun q i := (!(q i).1,(q i).2)
  left_inv q := by funext i; simp
  right_inv q := by funext i; simp

theorem fairScore_flip {k m : ℕ} (h : Fin m→ℝ) (c : Cell k) (a : CellDraw k m) (q : CoinDraw m) :
    fairScore h c a (mirrorCoin m q) = -fairScore h c a q := by
  unfold fairScore
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  change ind (a i=c)*sgn (!(q i).1)*h i = -(ind (a i=c)*sgn (q i).1*h i)
  rw [sgn_flip]
  ring

theorem fair_mean {k m : ℕ} (h : Fin m→ℝ) (c : Cell k) (a : CellDraw k m) :
    avg (fun q : CoinDraw m=>credit (fairScore h c a q))=1/2 := by
  have he := avg_equiv (mirrorCoin m) (fun q=>credit (fairScore h c a q))
  simp only [fairScore_flip,credit_neg,avg_sub,avg_const] at he
  linarith

theorem score_dominates_fair {k m : ℕ} {h : Fin m→ℝ} (hn : ∀ i, 0≤h i)
    (c : Cell k) (a : CellDraw k m) (q : CoinDraw m) :
    fairScore h c a q≤relativeScore h (combine a q) c := by
  apply sum_le_sum
  intro i _
  have hsgn (b : Coins) : sgn b.1≤sgn (good b) := by
    obtain ⟨a,b⟩ := b
    cases a <;> cases b <;> norm_num [sgn,good]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hsgn (q i)) (ind_nonneg _)) (hn i)

def conditionalGain {k m : ℕ} (h : Fin m→ℝ) (c : Cell k) (a : CellDraw k m) : ℝ :=
  avg (fun q : CoinDraw m=>credit (relativeScore h (combine a q) c))-1/2

theorem conditional_nonneg {k m : ℕ} {h : Fin m→ℝ} (hn : ∀ i, 0≤h i)
    (c : Cell k) (a : CellDraw k m) : 0≤conditionalGain h c a := by
  have hp := avg_mono (fun q=>credit_mono (score_dominates_fair hn c a q))
  rw [fair_mean] at hp
  exact sub_nonneg.mpr hp

theorem conditional_le_half {k m : ℕ} (h : Fin m→ℝ) (c : Cell k) (a : CellDraw k m) :
    conditionalGain h c a≤1/2 := by
  unfold conditionalGain
  have hh := avg_mono (fun q : CoinDraw m=>credit_le_one (relativeScore h (combine a q) c))
  rw [avg_const] at hh
  linarith

theorem conditional_empty {k m : ℕ} (h : Fin m→ℝ) {c : Cell k} {a : CellDraw k m}
    (hn : ¬present a c) : conditionalGain h c a=0 := by
  have hScore (q : CoinDraw m) : relativeScore h (combine a q) c=0 := by
    unfold relativeScore
    exact sum_eq_zero (fun i _=>by
      simp [inCell,ind,combine,show a i≠c from fun he=>hn ⟨i,he⟩])
  simp [conditionalGain,hScore,credit,avg_const]

theorem conditional_one {k m : ℕ} {h : Fin m→ℝ} (hp : ∀ i, 0<h i)
    {c : Cell k} {a : CellDraw k m} (hs : single a c) :
    conditionalGain h c a=1/4 := by
  obtain ⟨i,hi⟩ := hs
  have hS (q : CoinDraw m) : relativeScore h (combine a q) c=sgn (good (q i))*h i := by
    unfold relativeScore
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [inCell,ind,combine,hi.1]
    · intro j _ hj
      simp [inCell,ind,combine,hi.2 j hj]
  have he (q : CoinDraw m) : credit (relativeScore h (combine a q) c)=ind (good (q i)=true) := by
    rw [hS]
    rcases Bool.eq_false_or_eq_true (good (q i)) with h'|h' <;>
      simp [credit,sgn,ind,h',hp i,not_lt_of_ge (hp i).le]
  unfold conditionalGain
  simp_rw [he,avg_coord i (fun q : Coins=>ind (good q=true)),good_avg]
  norm_num

theorem gain_conditional {k m : ℕ} [NeZero k] (h : Fin m→ℝ) :
    finiteGain (k:=k) h=avg (fun c : Cell k=>avg (conditionalGain h c)) := by
  unfold finiteGain conditionalGain
  simp_rw [avg_draw,avg_sub,avg_const]

theorem gain_bounds {k m : ℕ} [NeZero k] {h : Fin m→ℝ} (hp : ∀ i, 0<h i) :
    (1/4)*((m:ℝ)/(width k:ℝ))*(1-1/(width k:ℝ))^(m-1) ≤ finiteGain (k:=k) h ∧
      finiteGain (k:=k) h ≤ (1/2)*((m:ℝ)/(width k:ℝ)) := by
  rw [gain_conditional]
  have hL (c : Cell k) (a : CellDraw k m) : (1/4)*ind (single a c)≤conditionalGain h c a := by
    by_cases hs : single a c
    · rw [conditional_one hp hs,show ind (single a c)=1 from if_pos hs,mul_one]
    · rw [show ind (single a c)=0 from if_neg hs,mul_zero]
      exact conditional_nonneg (fun i=>(hp i).le) c a
  have hU (c : Cell k) (a : CellDraw k m) : conditionalGain h c a≤(1/2)*ind (present a c) := by
    by_cases hs : present a c
    · rw [show ind (present a c)=1 from if_pos hs,mul_one]
      exact conditional_le_half h c a
    · rw [show ind (present a c)=0 from if_neg hs,mul_zero,conditional_empty h hs]
  constructor
  · have he (c : Cell k) := avg_mono (hL c)
    simp_rw [avg_mul,singleton_measure] at he
    have hh := avg_mono he
    rw [avg_const] at hh
    convert hh using 1 <;> ring
  · have h (c : Cell k) := avg_mono (hU c)
    simp_rw [avg_mul] at h
    have he (c : Cell k) := (h c).trans (mul_le_mul_of_nonneg_left (present_bound (m:=m) c) (by norm_num))
    have hh := avg_mono he
    rwa [avg_const] at hh

theorem risk_bounds {k m : ℕ} [NeZero k] {h : Fin m→ℝ} (hp : ∀ i, 0<h i) :
    (1/8)*((m:ℝ)/(width k:ℝ))*(1-1/(width k:ℝ))^(m-1) ≤ 1/2-finiteTestRisk (k:=k) h ∧
      1/2-finiteTestRisk (k:=k) h ≤ (1/4)*((m:ℝ)/(width k:ℝ)) := by
  rw [risk_gain]
  have h := gain_bounds (k:=k) hp
  constructor <;> linarith only [h.1,h.2]

#print axioms risk_bounds
end
end EMC
