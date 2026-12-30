import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace EMC

open Finset
open scoped BigOperators

noncomputable section

def avg {α : Type*} [Fintype α] (f : α→ℝ) : ℝ :=
  (∑ a, f a)/(Fintype.card α:ℝ)

def ind (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

theorem ind_nonneg (p : Prop) [Decidable p] : 0 ≤ ind p := by unfold ind; split <;> norm_num
theorem ind_le_one (p : Prop) [Decidable p] : ind p≤1 := by unfold ind; split <;> norm_num

theorem avg_eq {α : Type*} [Fintype α] {f g : α→ℝ} (h : ∀ a, f a=g a) :
    avg f=avg g := congrArg avg (funext h)

theorem avg_mono {α : Type*} [Fintype α] {f g : α→ℝ} (h : ∀ a, f a≤g a) :
    avg f≤avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (sum_le_sum (fun a _=>h a)) (by positivity)

theorem avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    avg (fun _ : α=>c)=c := by
  have h : (Fintype.card α:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  unfold avg
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ h]

@[simp] theorem avg_zero {α : Type*} [Fintype α] : avg (fun _ : α=>0)=0 := by
  simp [avg]

theorem avg_add {α : Type*} [Fintype α] (f g : α→ℝ) :
    avg (fun a=>f a+g a)=avg f+avg g := by simp [avg,sum_add_distrib,add_div]

theorem avg_sub {α : Type*} [Fintype α] (f g : α→ℝ) :
    avg (fun a=>f a-g a)=avg f-avg g := by simp [avg,sum_sub_distrib,sub_div]

theorem avg_mul {α : Type*} [Fintype α] (c : ℝ) (f : α→ℝ) :
    avg (fun a=>c*f a)=c*avg f := by simp [avg,←mul_sum,mul_div_assoc]

theorem avg_right_mul {α : Type*} [Fintype α] (c : ℝ) (f : α→ℝ) :
    avg (fun a=>f a*c)=avg f*c := by simp_rw [mul_comm _ c]; rw [avg_mul,mul_comm]

theorem avg_div {α : Type*} [Fintype α] (c : ℝ) (f : α→ℝ) :
    avg (fun a=>f a/c)=avg f/c := by simp only [div_eq_mul_inv,avg_right_mul]

theorem avg_sum {α β : Type*} [Fintype α] (S : Finset β) (f : β→α→ℝ) :
    avg (fun a=>∑ b∈S,f b a)=∑ b∈S,avg (f b) := by
  classical
  unfold avg
  rw [sum_comm,sum_div]

theorem avg_product {α β : Type*} [Fintype α] [Fintype β] (f : α×β→ℝ) :
    avg f=avg (fun a=>avg (fun b=>f (a,b))) := by
  unfold avg
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp only [←sum_div,div_div,mul_comm (Fintype.card β:ℝ) (Fintype.card α:ℝ)]

theorem avg_mul_pair {α β : Type*} [Fintype α] [Fintype β] (f : α→ℝ) (g : β→ℝ) :
    avg (fun p : α×β=>f p.1*g p.2)=avg f*avg g := by
  rw [avg_product]
  simp only [avg_mul,avg_right_mul]

theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α≃β) (f : β→ℝ) :
    avg (fun a=>f (e a))=avg f := by
  unfold avg
  rw [e.sum_comp,Fintype.card_congr e]

theorem avg_indicator_single {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    avg (fun x : α=>ind (x=a))=1/(Fintype.card α:ℝ) := by
  unfold avg ind
  rw [sum_ite_eq',if_pos (mem_univ _)]

theorem avg_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι→Type*}
    [∀ i,Fintype (α i)] (f : ∀ i, α i→ℝ) :
    avg (fun a : (i : ι)→α i =>∏ i,f i (a i)) = ∏ i, avg (f i) := by
  unfold avg
  rw [Fintype.card_pi,Nat.cast_prod,←Fintype.prod_sum,prod_div_distrib]

theorem prod_pick {ι α : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (f : α→ℝ) (a : ι→α) :
    (∏ j, if j=i then f (a j) else 1)=f (a i) := by simp

theorem avg_coord {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (i : ι) (f : α→ℝ) : avg (fun a : ι→α=>f (a i))=avg f := by
  rw [avg_eq (g:=fun a : ι→α=>∏ j, if j=i then f (a j) else 1) (fun a=>(prod_pick i f a).symm),
    avg_pi (fun (j : ι) (x : α)=>if j=i then f x else 1)]
  have he (j : ι) : avg (fun x=>if j=i then f x else 1) = if j=i then avg f else 1 := by
    by_cases h : j=i <;> simp [h,avg_const]
  simp_rw [he]
  simp

theorem avg_two {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    {i j : ι} (hij : i≠j) (f g : α→ℝ) :
    avg (fun a : ι→α=>f (a i)*g (a j))=avg f*avg g := by
  classical
  let H (k : ι) (x : α) : ℝ := if k=i then f x else if k=j then g x else 1
  have hp (a : ι→α) : (∏ k,H k (a k))=f (a i)*g (a j) := by
    have he (k : ι) :
        H k (a k)=(if k=i then f (a k) else 1)*(if k=j then g (a k) else 1) := by
      by_cases hi : k=i
      · subst k; simp [H,hij]
      · by_cases hj : k=j <;> simp [H,hi,hj,Ne.symm hij]
    simp_rw [he,prod_mul_distrib]
    rw [prod_pick i f a,prod_pick j g a]
  rw [avg_eq (g:=fun a : ι→α=>∏ k,H k (a k)) (fun a=>(hp a).symm),avg_pi]
  have he (k : ι) : avg (H k)=
      (if k=i then avg f else 1)*(if k=j then avg g else 1) := by
    by_cases hi : k=i
    · subst k; simp [H,hij]
    · by_cases hj : k=j <;> simp [H,hi,hj,avg_const,Ne.symm hij]
  simp_rw [he,prod_mul_distrib]
  simp

theorem avg_sq_bound {α : Type*} [Fintype α] [Nonempty α] (f : α→ℝ) :
    avg (fun a=>|f a|) ≤ Real.sqrt (avg (fun a=>(f a)^2)) := by
  let t := Real.sqrt (avg (fun a=>(f a)^2))
  have hμ : 0≤avg (fun a=>(f a)^2) := by simpa using avg_mono (fun a=>sq_nonneg (f a))
  have ht : t^2=avg (fun a=>(f a)^2) := Real.sq_sqrt hμ
  have htn : 0≤t := Real.sqrt_nonneg _
  by_cases hp : 0<t
  · have hpw (a : α) : 2*t*|f a|≤(f a)^2+t^2 := by
      have h := sq_nonneg (|f a|-t)
      rw [sub_sq,sq_abs] at h
      linarith
    have h := avg_mono hpw
    rw [avg_mul,avg_add,avg_const,←ht] at h
    by_contra! hg
    have hh := mul_lt_mul_of_pos_left hg (show 0<2*t by positivity)
    nlinarith only [h,hh]
  · have hz : t=0 := le_antisymm (le_of_not_gt hp) htn
    have hf (a : α) : f a=0 := by
      have hh : (∑ x, (f x)^2) = 0 := by
        have hh' : avg (fun a=>(f a)^2)=0 := by rw [←ht,hz]; norm_num
        have hnn : (Fintype.card α:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
        exact (div_eq_zero_iff.mp hh').resolve_right hnn
      have he : (f a)^2≤∑ x, (f x)^2 := single_le_sum (fun x _=>sq_nonneg (f x)) (mem_univ _)
      rw [hh] at he
      nlinarith
    change avg (fun a=>|f a|)≤t
    simp [hf,hz]

#print axioms avg_two
#print axioms avg_sq_bound

end
end EMC
