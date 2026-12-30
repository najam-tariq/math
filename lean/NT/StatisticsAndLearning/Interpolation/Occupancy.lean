import NT.StatisticsAndLearning.Interpolation.Cells

namespace EMC

open Finset
open scoped BigOperators

noncomputable section

abbrev CellDraw (k m : ℕ) := Fin m→Cell k
abbrev CoinDraw (m : ℕ) := Fin m→Coins

def combine {k m : ℕ} (a : CellDraw k m) (b : CoinDraw m) : Draw k m := fun i=>(a i,b i)

def drawEquiv (k m : ℕ) : CellDraw k m × CoinDraw m ≃ Draw k m where
  toFun t := combine t.1 t.2
  invFun d := (fun i=>(d i).1,fun i=>(d i).2)
  left_inv := by intro t; rfl
  right_inv := by intro d; funext i; exact Prod.eta _

theorem avg_draw {k m : ℕ} (f : Draw k m→ℝ) :
    avg f = avg (fun a : CellDraw k m => avg (fun b : CoinDraw m=>f (combine a b))) := by
  rw [←avg_equiv (drawEquiv k m) f,avg_product]
  rfl

def present {k m : ℕ} (a : CellDraw k m) (c : Cell k) : Prop := ∃ i, a i=c
def only {k m : ℕ} (a : CellDraw k m) (c : Cell k) (i : Fin m) : Prop :=
  a i=c ∧ ∀ j, j≠i → a j≠c
def single {k m : ℕ} (a : CellDraw k m) (c : Cell k) : Prop := ∃ i, only a c i

def double {k m : ℕ} (a : CellDraw k m) (c : Cell k) : Prop :=
  ∃ i j : Fin m, i≠j ∧ a i=c ∧ a j=c

instance {k m : ℕ} (a : CellDraw k m) (c : Cell k) : Decidable (present a c) := by unfold present; infer_instance
instance {k m : ℕ} (a : CellDraw k m) (c : Cell k) (i : Fin m) : Decidable (only a c i) := by unfold only; infer_instance
instance {k m : ℕ} (a : CellDraw k m) (c : Cell k) : Decidable (single a c) := by unfold single; infer_instance
instance {k m : ℕ} (a : CellDraw k m) (c : Cell k) : Decidable (double a c) := by unfold double; infer_instance

theorem ind_forall {ι : Type*} [Fintype ι] (P : ι→Prop) [DecidablePred P] :
    ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases h : ∀ i, P i
  · unfold ind
    rw [if_pos h]
    exact (prod_eq_one (fun i _=>if_pos (h i))).symm
  · rw [show ind (∀ i,P i)=0 from if_neg h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

theorem present_bound {k m : ℕ} [NeZero k] (c : Cell k) :
    avg (fun a : CellDraw k m=>ind (present a c))≤(m:ℝ)/(width k:ℝ) := by
  have h (a : CellDraw k m) : ind (present a c)≤∑ i, ind (a i=c) := by
    by_cases h : present a c
    · obtain ⟨i,hi⟩ := h
      have hs := single_le_sum (f:=fun i=>ind (a i=c)) (fun j _=>ind_nonneg _) (mem_univ i)
      simpa [ind,hi,show present a c from ⟨i,hi⟩] using hs
    · rw [show ind (present a c)=0 from if_neg h]
      exact sum_nonneg (fun i _=>ind_nonneg _)
  refine (avg_mono h).trans ?_
  rw [avg_sum]
  simp_rw [avg_coord _ (fun x : Cell k=>ind (x=c)),avg_indicator_single,cell_card,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem one_occupant_unique {k m : ℕ} {a : CellDraw k m} {c : Cell k}
    {i j : Fin m} (hi : only a c i) (hj : only a c j) : i=j := by
  by_contra h
  exact hi.2 j (Ne.symm h) hj.1

theorem singleton_sum {k m : ℕ} (a : CellDraw k m) (c : Cell k) :
    ind (single a c) = ∑ i, ind (only a c i) := by
  by_cases h : single a c
  · obtain ⟨i,hi⟩ := h
    rw [show ind (single a c)=1 from if_pos ⟨i,hi⟩,sum_eq_single_of_mem i (mem_univ _)]
    · exact (show ind (only a c i)=1 from if_pos hi).symm
    · intro j _ hj
      exact if_neg (fun hc=>hj (one_occupant_unique hc hi))
  · rw [show ind (single a c)=0 from if_neg h]
    exact (sum_eq_zero (fun i _=>if_neg (fun hi=>h ⟨i,hi⟩))).symm

theorem avg_not_cell {k : ℕ} [NeZero k] (c : Cell k) :
    avg (fun x : Cell k=>ind (x≠c))=1-1/(width k:ℝ) := by
  have hf (x : Cell k) : ind (x≠c)=1-ind (x=c) := by by_cases h : x=c <;> simp [ind,h]
  simp_rw [hf,avg_sub,avg_const,avg_indicator_single,cell_card]

theorem only_measure {k m : ℕ} [NeZero k] (c : Cell k) (i : Fin m) :
    avg (fun a : CellDraw k m=>ind (only a c i)) =
    (1/(width k:ℝ))*(1-1/(width k:ℝ))^(m-1) := by
  let P (j : Fin m) (c' : Cell k) : Prop := if j=i then c'=c else c'≠c
  haveI (j : Fin m) (c' : Cell k) : Decidable (P j c') := by unfold P; split <;> infer_instance
  have h (a : CellDraw k m) : only a c i ↔ ∀ j, P j (a j) := by
    constructor
    · intro he j
      by_cases hi : j=i
      · subst j; simpa [P] using he.1
      · simpa [P,hi] using he.2 j hi
    · intro he
      refine ⟨by simpa [P] using he i,?_⟩
      intro j hj
      simpa [P,hj] using he j
  have he (a : CellDraw k m) : ind (only a c i)=∏ j, ind (P j (a j)) := by
    rw [←ind_forall]
    unfold ind
    by_cases h' : only a c i
    · rw [if_pos h',if_pos ((h a).mp h')]
    · rw [if_neg h',if_neg (fun hx=>h' ((h a).mpr hx))]
  simp_rw [he]
  rw [avg_pi (fun j (x : Cell k)=>ind (P j x))]
  have hf (j : Fin m) :
      avg (fun x : Cell k=>ind (P j x)) = if j=i then 1/(width k:ℝ) else 1-1/(width k:ℝ) := by
    by_cases h : j=i
    · simp only [P,h,if_true]
      rw [avg_indicator_single,cell_card]
    · simp [P,h,avg_not_cell]
  simp_rw [hf]
  rw [←prod_erase_mul _ _ (mem_univ i)]
  simp only [if_true]
  have hf' (j : Fin m) (hj : j∈(univ : Finset (Fin m)).erase i) :
      (if j=i then 1/(width k:ℝ) else 1-1/(width k:ℝ))=1-1/(width k:ℝ) := if_neg (mem_erase.mp hj).1
  rw [prod_congr rfl hf',prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  ring

theorem singleton_measure {k m : ℕ} [NeZero k] (c : Cell k) :
    avg (fun a : CellDraw k m=>ind (single a c)) =
    ((m:ℝ)/(width k:ℝ))*(1-1/(width k:ℝ))^(m-1) := by
  simp_rw [singleton_sum,avg_sum,only_measure]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem double_bound {k m : ℕ} [NeZero k] (c : Cell k) :
    avg (fun a : CellDraw k m=>ind (double a c))≤((m:ℝ)/(width k:ℝ))^2 := by
  classical
  have h (a : CellDraw k m) :
      ind (double a c)≤ ∑ i : Fin m, ∑ j∈(univ : Finset (Fin m)).erase i,
        ind (a i=c)*ind (a j=c) := by
    by_cases he : double a c
    · obtain ⟨i,j,hij,hi,hj⟩ := he
      have hJ := single_le_sum (f:=fun j=>ind (a i=c)*ind (a j=c))
        (fun _ _=>mul_nonneg (ind_nonneg _) (ind_nonneg _))
        (mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩)
      have hI := single_le_sum (f:=fun i=>∑ j∈(univ : Finset (Fin m)).erase i,ind (a i=c)*ind (a j=c))
        (fun _ _=>sum_nonneg (fun _ _=>mul_nonneg (ind_nonneg _) (ind_nonneg _))) (mem_univ i)
      simpa [ind,hi,hj,show double a c from ⟨i,j,hij,hi,hj⟩] using hJ.trans hI
    · rw [show ind (double a c)=0 from if_neg he]
      exact sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>mul_nonneg (ind_nonneg _) (ind_nonneg _)))
  refine (avg_mono h).trans ?_
  rw [avg_sum]
  have hInner (i : Fin m) :
      avg (fun a : CellDraw k m=>∑ j∈(univ : Finset (Fin m)).erase i,ind (a i=c)*ind (a j=c)) =
      ((m-1:ℕ):ℝ)*(1/(width k:ℝ))^2 := by
    rw [avg_sum]
    have he (j : Fin m) (hj : j∈(univ : Finset (Fin m)).erase i) :
        avg (fun a : CellDraw k m=>ind (a i=c)*ind (a j=c))=(1/(width k:ℝ))^2 := by
      rw [avg_two (Ne.symm (mem_erase.mp hj).1)
        (fun x : Cell k=>ind (x=c)) (fun x : Cell k=>ind (x=c)),
        avg_indicator_single,cell_card,pow_two]
    rw [sum_congr rfl he,sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [hInner,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hm : ((m-1:ℕ):ℝ)≤m := by exact_mod_cast Nat.sub_le m 1
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity : 0≤(m:ℝ)))
    (sq_nonneg (1/(width k:ℝ)))
  have he : ((m:ℝ)/(width k:ℝ))^2=(m:ℝ)*m*(1/(width k:ℝ))^2 := by ring
  rw [he]
  nlinarith only [hh]

theorem bernoulli_lower {p : ℝ} (hp : 0≤p) (hq : p≤1) (m : ℕ) :
    1-(m:ℝ)*p≤(1-p)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    have hh := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hq)
    have h := mul_nonneg (show 0≤(m:ℝ) by positivity) (sq_nonneg p)
    nlinarith only [hh,h]

#print axioms singleton_measure
#print axioms double_bound

end
end EMC
