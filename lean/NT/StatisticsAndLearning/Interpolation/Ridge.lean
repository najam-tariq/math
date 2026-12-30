import NT.StatisticsAndLearning.Interpolation.Geometry

namespace EMC

open Finset
open scoped BigOperators

noncomputable section

def label {k : ℕ} (a : Observation k) : ℝ := sgn a.1.1 * sgn (good a.2)

def ridgeDen {k m : ℕ} (lam : ℝ) (h : Fin m→ℝ) (a : Draw k m) (c : Cell k) : ℝ :=
  lam+∑ i, inCell c (a i)*(h i)^2

def ridgeNum {k m : ℕ} (h : Fin m→ℝ) (a : Draw k m) (c : Cell k) : ℝ :=
  ∑ i, inCell c (a i)*label (a i)*h i

def fit {k m : ℕ} (lam : ℝ) (h : Fin m→ℝ) (a : Draw k m) (c : Cell k) : ℝ :=
  ridgeNum h a c/ridgeDen lam h a c

def ridgeCost {k m : ℕ} (lam : ℝ) (h : Fin m→ℝ) (a : Draw k m) (w : Cell k→ℝ) : ℝ :=
  (∑ i, (label (a i)-w (a i).1*h i)^2)+lam*∑ c,(w c)^2

theorem ridgeDen_pos {k m : ℕ} {lam : ℝ} (hl : 0<lam) (h : Fin m→ℝ) (a : Draw k m) (c : Cell k) :
    0<ridgeDen lam h a c := by
  unfold ridgeDen
  have hh : 0≤∑ i, inCell c (a i)*(h i)^2 :=
    sum_nonneg (fun _ _=>mul_nonneg (ind_nonneg _) (sq_nonneg _))
  linarith

theorem group_by_cell {k m : ℕ} (a : Draw k m) (f : Fin m→Cell k→ℝ) :
    (∑ i,f i (a i).1)=∑ c : Cell k, ∑ i, inCell c (a i)*f i c := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (a i).1 (mem_univ _)]
  · simp [inCell,ind]
  · intro c _ hc
    simp [inCell,ind,Ne.symm hc]

theorem ridge_expansion {k m : ℕ} (lam : ℝ) (h : Fin m→ℝ) (a : Draw k m) (w : Cell k→ℝ) :
    ridgeCost lam h a w =
    (∑ i,(label (a i))^2) +
      ∑ c : Cell k, (ridgeDen lam h a c*(w c)^2-2*ridgeNum h a c*w c) := by
  have he (i : Fin m) :
      (label (a i)-w (a i).1*h i)^2 =
        (label (a i))^2 + ((w (a i).1)^2*(h i)^2-2*w (a i).1*label (a i)*h i) := by ring
  unfold ridgeCost
  simp_rw [he,sum_add_distrib]
  rw [group_by_cell a (fun i c=>(w c)^2*(h i)^2-2*w c*label (a i)*h i),mul_sum]
  rw [add_assoc,←sum_add_distrib]
  apply congrArg ((∑ i,(label (a i))^2)+·)
  apply sum_congr rfl
  intro c _
  unfold ridgeDen ridgeNum
  have hS (i : Fin m) :
      inCell c (a i)*((w c)^2*(h i)^2-2*w c*label (a i)*h i) =
        (inCell c (a i)*(h i)^2)*(w c)^2-2*w c*(inCell c (a i)*label (a i)*h i) := by ring
  simp_rw [hS,sum_sub_distrib,←sum_mul,←mul_sum]
  ring

theorem unique_ridge_fit {k m : ℕ} {lam : ℝ} (hl : 0<lam) (h : Fin m→ℝ) (a : Draw k m) :
    (∀ w, ridgeCost lam h a (fit lam h a)≤ridgeCost lam h a w) ∧
    ∀ w, ridgeCost lam h a w=ridgeCost lam h a (fit lam h a)→w=fit lam h a := by
  let z := fit lam h a
  have H (c : Cell k) : ridgeDen lam h a c * z c = ridgeNum h a c := by
    unfold z fit
    field_simp [(ridgeDen_pos hl h a c).ne']
  have he (w : Cell k→ℝ) :
      ridgeCost lam h a w-ridgeCost lam h a z =
        ∑ c, ridgeDen lam h a c*(w c-z c)^2 := by
    rw [ridge_expansion,ridge_expansion,add_sub_add_left_eq_sub,←sum_sub_distrib]
    apply sum_congr rfl
    intro c _
    rw [←H c]
    ring
  have hn (w : Cell k→ℝ) (c : Cell k) :
      0≤ridgeDen lam h a c*(w c-z c)^2 := mul_nonneg (ridgeDen_pos hl h a c).le (sq_nonneg _)
  refine ⟨fun w=>sub_nonneg.mp ((he w).symm ▸ sum_nonneg (fun c _=>hn w c)),fun w hw=>?_⟩
  funext c
  have hs : (∑ c, ridgeDen lam h a c*(w c-z c)^2)=0 := by rw [←he,hw,sub_self]
  have hq := single_le_sum (f:=fun c=>ridgeDen lam h a c*(w c-z c)^2) (fun j _=>hn w j) (mem_univ c)
  rw [hs] at hq
  change w c=z c
  by_contra hc
  have hp := mul_pos (ridgeDen_pos hl h a c) (sq_pos_of_ne_zero (sub_ne_zero.mpr hc))
  exact (not_lt_of_ge hq) hp

theorem numerator_relative {k m : ℕ} (h : Fin m→ℝ) (a : Draw k m) (c : Cell k) :
    ridgeNum h a c=sgn c.1*relativeScore h a c := by
  unfold ridgeNum relativeScore
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : (a i).1=c
  · simp only [label,hi]
    ring
  · simp [inCell,ind,hi]

def network {k : ℕ} (p : Bool) (w : Cell k→ℝ) (x : ℝ) : ℝ :=
  ∑ c, w c*basisFeature p c x

theorem network_at {k : ℕ} [NeZero k] (p : Bool) (w : Cell k→ℝ) (c : Cell k) (t : Mark) :
    network p w (position c t)=w c*bump p (width k) (t:ℝ) := by
  unfold network
  simp_rw [basis_at,mul_ite,mul_zero]
  rw [sum_ite_eq',if_pos (mem_univ _)]

def predict (s : ℝ) : Bool := decide (0<s)

theorem ridge_predict_relative {k m : ℕ} [NeZero k] (p : Bool) {lam : ℝ} (hl : 0<lam)
    (h : Fin m→ℝ) (a : Draw k m) (c : Cell k) (t : Mark) :
    decide (predict (network p (fit lam h a) (position c t))=c.1) =
      relativePrediction c (relativeScore h a c) := by
  rw [network_at]
  let A := relativeScore h a c
  let T := bump p (width k) (t:ℝ)
  let D := ridgeDen lam h a c
  have hT : 0<T := bump_pos p (width_pos k) t
  have hD : 0<D := ridgeDen_pos hl h a c
  have hS : fit lam h a c*T=sgn c.1*(A*(T/D)) := by
    unfold fit
    rw [numerator_relative h a c]
    change (sgn c.1*A)/D*T=_
    ring
  rw [hS]
  have hx : 0<T/D := div_pos hT hD
  have hh : 0<A*(T/D) ↔ 0<A := by
    simpa only [zero_mul] using (mul_lt_mul_iff_left₀ hx : 0*(T/D)<A*(T/D) ↔ 0<A)
  have hn : A*(T/D)<0 ↔ A<0 := by
    simpa only [zero_mul] using (mul_lt_mul_iff_left₀ hx : A*(T/D)<0*(T/D) ↔ A<0)
  change decide (predict (sgn c.1*(A*(T/D)))=c.1) = relativePrediction c A
  by_cases hc : c.1=true
  · simp only [predict,relativePrediction,sgn,hc,if_true,one_mul,hh,Bool.not_true]
    by_cases ha : 0<A <;> simp [ha]
  · have he : c.1=false := Bool.eq_false_of_not_eq_true hc
    simp only [predict,relativePrediction,sgn,he,Bool.false_eq_true,if_false,neg_one_mul,
      neg_pos,hn,Bool.not_false]
    by_cases ha : A<0
    · simp [ha,not_lt_of_ge ha.le]
    · by_cases h' : 0<A <;> simp [ha,h']

#print axioms unique_ridge_fit
#print axioms ridge_predict_relative

end
end EMC
