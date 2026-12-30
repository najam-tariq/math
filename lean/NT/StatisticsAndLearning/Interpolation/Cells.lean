import NT.StatisticsAndLearning.Interpolation.FiniteMean

namespace EMC

open Finset
open scoped BigOperators

noncomputable section

abbrev Cell (k : ℕ) := Bool×Fin k
abbrev Coins := Bool×Bool
abbrev Observation (k : ℕ) := Cell k×Coins
abbrev Draw (k m : ℕ) := Fin m→Observation k

def width (k : ℕ) : ℕ := 2*k

@[simp] theorem cell_card (k : ℕ) : Fintype.card (Cell k)=width k := by
  simp [Fintype.card_prod,width]

theorem width_pos (k : ℕ) [NeZero k] : 0<width k := by unfold width; exact Nat.mul_pos (by decide) (NeZero.pos k)

theorem width_real_pos (k : ℕ) [NeZero k] : (0:ℝ)<(width k:ℝ) := by exact_mod_cast width_pos k

def good (c : Coins) : Bool := c.1 || c.2
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_sq (b : Bool) : (sgn b)^2=1 := by cases b <;> norm_num [sgn]

theorem sgn_flip (b : Bool) : sgn (!b)= -sgn b := by cases b <;> norm_num [sgn]

theorem avg_bool (f : Bool→ℝ) : avg f=(f false+f true)/2 := by simp [avg,add_comm]

theorem good_avg (b : Bool) : avg (fun c : Coins=>ind (good c=b)) = if b then 3/4 else 1/4 := by
  rw [avg_product]
  simp_rw [avg_bool]
  cases b <;> norm_num [good,ind]

theorem sign_avg : avg (fun c : Coins=>sgn (good c))=1/2 := by
  rw [avg_product]
  simp_rw [avg_bool]
  norm_num [sgn,good]

theorem cell_factor {k : ℕ} (c : Cell k) (f : Coins→ℝ) :
    avg (fun a : Observation k=>ind (a.1=c)*f a.2)=avg f/(width k:ℝ) := by
  rw [avg_mul_pair (fun a : Cell k=>ind (a=c)) f,avg_indicator_single,cell_card]
  ring

def inCell {k : ℕ} (c : Cell k) (a : Observation k) : ℝ := ind (a.1=c)
def joint {k : ℕ} (c : Cell k) (b : Bool) (a : Observation k) : ℝ := ind (a.1=c ∧ good a.2=b)
def contribution {k : ℕ} (c : Cell k) (a : Observation k) : ℝ := inCell c a * sgn (good a.2)

theorem inCell_avg {k : ℕ} (c : Cell k) :
    avg (inCell c)=1/(width k:ℝ) := by
  have h := cell_factor c (fun _=>1)
  simpa [inCell,avg_const] using h

theorem joint_avg {k : ℕ} (c : Cell k) (b : Bool) :
    avg (joint c b)=(if b then 3/4 else 1/4)/(width k:ℝ) := by
  rw [←good_avg b,←cell_factor c (fun s=>ind (good s=b))]
  apply avg_eq
  intro a
  unfold joint ind
  split <;> split <;> split <;> simp_all

theorem contribution_avg {k : ℕ} (c : Cell k) :
    avg (contribution c)=(1/2)/(width k:ℝ) := by
  have h := cell_factor c (fun a=>sgn (good a))
  rwa [sign_avg] at h

theorem contribution_sq_avg {k : ℕ} (c : Cell k) :
    avg (fun a=>(contribution c a)^2)=1/(width k:ℝ) := by
  rw [←inCell_avg c]
  apply avg_eq
  intro a
  rw [contribution,mul_pow,sgn_sq,mul_one,inCell]
  unfold ind
  split <;> norm_num

def clash {k : ℕ} (a b : Observation k) : Prop := a.1=b.1 ∧ good a.2≠good b.2

instance {k : ℕ} (a b : Observation k) : Decidable (clash a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem ind_and (p q : Prop) [Decidable p] [Decidable q] :
    ind (p∧q)=ind p*ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind,hp,hq]

theorem ind_bool_diff (a b : Bool) :
    ind (a≠b)=ind (a=true)*ind (b=false)+ind (a=false)*ind (b=true) := by
  cases a <;> cases b <;> norm_num [ind]

theorem clash_expansion {k : ℕ} (a b : Observation k) :
    ind (clash a b)=∑ c : Cell k,
      (joint c true a*joint c false b+joint c false a*joint c true b) := by
  rw [sum_eq_single_of_mem a.1 (mem_univ _)]
  · have h : ind (b.1=a.1)=ind (a.1=b.1) := by
      by_cases h : a.1=b.1
      · exact (show ind (b.1=a.1)=1 from if_pos h.symm).trans
          (show ind (a.1=b.1)=1 from if_pos h).symm
      · exact (show ind (b.1=a.1)=0 from if_neg (Ne.symm h)).trans
          (show ind (a.1=b.1)=0 from if_neg h).symm
    simp only [clash,joint,ind_and,ind_bool_diff,h,
      show ind True=1 from if_pos trivial,one_mul]
    ring
  · intro c _ hc
    simp [joint,ind,Ne.symm hc]

theorem clash_avg {k m : ℕ} [NeZero k] {i j : Fin m} (hij : i≠j) :
    avg (fun a : Draw k m=>ind (clash (a i) (a j)))=3/(8*(width k:ℝ)) := by
  simp_rw [clash_expansion,avg_sum,avg_add,avg_two hij,joint_avg]
  simp only [Bool.false_eq_true,if_true,if_false,sum_const,card_univ,cell_card,nsmul_eq_mul]
  field_simp [(width_real_pos k).ne']
  <;> ring

def relativeScore {k m : ℕ} (h : Fin m→ℝ) (a : Draw k m) (c : Cell k) : ℝ :=
  ∑ i, inCell c (a i)*sgn (good (a i).2)*h i

/-- Predict the relative label in the cell, with fixed absolute false
as the default when the score vanishes. -/
def relativePrediction {k : ℕ} (c : Cell k) (s : ℝ) : Bool :=
  if 0<s then true else if s<0 then false else !c.1

def empiricalMistake {k m : ℕ} (h : Fin m→ℝ) (a : Draw k m) (i : Fin m) : ℝ :=
  ind (relativePrediction (a i).1 (relativeScore h a (a i).1) ≠ good (a i).2)

def empirical {k m : ℕ} (h : Fin m→ℝ) (a : Draw k m) : ℝ :=
  (∑ i, empiricalMistake h a i)/(m:ℝ)

theorem relativeScore_correct {k m : ℕ} {h : Fin m→ℝ} (hpos : ∀ i, 0<h i)
    (a : Draw k m) (i : Fin m)
    (hc : ∀ j, (a j).1=(a i).1 → good (a j).2=good (a i).2) :
    relativePrediction (a i).1 (relativeScore h a (a i).1)=good (a i).2 := by
  have he : relativeScore h a (a i).1 = sgn (good (a i).2)*∑ j, inCell (a i).1 (a j)*h j := by
    unfold relativeScore
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases hj : (a j).1=(a i).1
    · rw [hc j hj]
      ring
    · simp [inCell,ind,hj]
  have hsum : 0<∑ j, inCell (a i).1 (a j)*h j := by
    have hb : h i ≤∑ j, inCell (a i).1 (a j)*h j := by
      have hh := single_le_sum (f:=fun j=>inCell (a i).1 (a j)*h j)
        (fun j _=>mul_nonneg (ind_nonneg _) (hpos j).le) (mem_univ i)
      simpa [inCell,ind] using hh
    exact (hpos i).trans_le hb
  cases hz : good (a i).2
  · have ht : relativeScore h a (a i).1<0 := by rw [he,hz]; simp [sgn,hsum]
    simp [relativePrediction,ht,not_lt_of_ge ht.le]
  · have ht : 0<relativeScore h a (a i).1 := by rw [he,hz]; simpa [sgn] using hsum
    simp [relativePrediction,ht]

#print axioms clash_avg
#print axioms relativeScore_correct
end
end EMC
