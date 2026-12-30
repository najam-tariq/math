import NT.StatisticsAndLearning.Interpolation.Minority
import Mathlib.Data.Fintype.Powerset

namespace EMC

open Finset
open scoped BigOperators

noncomputable section

def occupied {k m : ℕ} (c : Cell k) (a : CellDraw k m) : Finset (Fin m) :=
  univ.filter (fun i=>a i=c)

theorem cell_count_sum {k m : ℕ} (a : CellDraw k m) :
    (∑ c : Cell k,(occupied c a).card)=m := by
  unfold occupied
  have he := card_eq_sum_card_fiberwise (s:=(univ : Finset (Fin m))) (t:=univ)
    (f:=a) (fun _ _=>mem_univ _)
  simpa using he.symm

theorem sum_restricted_abs {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    avg (fun q : ι→Coins=>|∑ i∈S,sgn (good (q i))|)=meanAbsSign S.card := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : ι=>i∈S) (fun _=>Coins)
  rw [←avg_equiv e.symm (fun q : ι→Coins=>|∑ i∈S,sgn (good (q i))|),avg_product]
  have he (a : (i : ↥S)→Coins) (b : (i : {i : ι // i∉S})→Coins) :
      (∑ i∈S,sgn (good (e.symm (a,b) i)))=∑ i : ↥S, sgn (good (a i)) := by
    rw [←Finset.sum_coe_sort]
    exact sum_congr rfl (fun i _=>by simp [e,i.prop])
  simp_rw [he,avg_const]
  let f : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let g : CoinDraw S.card≃(↥S→Coins) := Equiv.arrowCongr f.symm (Equiv.refl Coins)
  rw [←avg_equiv g (fun a : ↥S→Coins=>|∑ i : ↥S,sgn (good (a i))|)]
  unfold meanAbsSign
  apply avg_eq
  intro a
  congr 1
  have heq (i : ↥S) : (g a) i=a (f i) := rfl
  simp only [heq,totalSign]
  exact f.sum_comp (fun i=>sgn (good (a i)))

theorem abs_cell_conditioned {k m : ℕ} (a : CellDraw k m) (c : Cell k) :
    avg (fun q : CoinDraw m=>|labelImbalance (combine a q) c|) =
      meanAbsSign (occupied c a).card := by
  have he (q : CoinDraw m) : labelImbalance (combine a q) c=∑ i∈occupied c a,sgn (good (q i)) := by
    unfold labelImbalance occupied
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : a i=c <;> simp [contribution,inCell,ind,combine,h]
  simp_rw [he]
  exact sum_restricted_abs (occupied c a)

theorem signed_majority {k : ℕ} (c : Cell k) (z : ℝ) :
    sgn (relativePrediction c z)*z=|z| := by
  by_cases h : 0<z
  · simp [relativePrediction,sgn,h,abs_of_nonneg h.le]
  · by_cases h' : z<0
    · simp [relativePrediction,sgn,h,h',abs_of_nonpos h'.le]
    · have he : z=0 := by linarith
      simp [he]

theorem majority_empirical_identity {k m : ℕ} (a : Draw k m) :
    2*(∑ i, empiricalMistake (fun _=>1) a i) =
      (m:ℝ)-∑ c : Cell k, |labelImbalance a c| := by
  let p (c : Cell k) := relativePrediction c (relativeScore (fun _=>1) a c)
  have hMove (i : Fin m) :
      sgn (p (a i).1)*sgn (good (a i).2)=∑ c : Cell k, sgn (p c)*contribution c (a i) := by
    symm
    rw [sum_eq_single_of_mem (a i).1 (mem_univ _)]
    · simp [contribution,inCell,ind]
    · intro c _ hne
      simp [contribution,inCell,ind,Ne.symm hne]
  have hOne (i : Fin m) :
      2*empiricalMistake (fun _=>1) a i=1-∑ c : Cell k, sgn (p c)*contribution c (a i) := by
    change 2*ind (p (a i).1≠good (a i).2)=_
    rw [mismatch_eq,hMove]
  rw [mul_sum]
  simp_rw [hOne,sum_sub_distrib]
  rw [sum_comm (s:=(univ : Finset (Fin m))) (t:=(univ : Finset (Cell k)))]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,←mul_sum]
  congr 1
  apply sum_congr rfl
  intro c _
  have he : relativeScore (fun _=>1) a c=labelImbalance a c := by simp [relativeScore,labelImbalance,contribution]
  unfold p
  rw [he]
  exact signed_majority _ _

theorem count_minor (n : ℕ) : (n:ℝ)*minority n=((n:ℝ)-meanAbsSign n)/2 := by
  by_cases hn : n=0
  · subst n; simp [minority,meanAbsSign,totalSign,avg_const]
  · unfold minority
    rw [if_neg hn]
    have h : (n:ℝ)≠0 := by exact_mod_cast hn
    field_simp
    <;> ring

theorem majority_cell_formula {k m : ℕ} [NeZero k] (hm : 0<m) :
    majorityTraining k m =
      (∑ c : Cell k, avg (fun a : CellDraw k m=>
        ((occupied c a).card:ℝ)*minority (occupied c a).card))/(m:ℝ) := by
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have he (a : CellDraw k m) (q : CoinDraw m) :
      empirical (fun _=>1) (combine a q) =
       (∑ c : Cell k, (((occupied c a).card:ℝ)-|labelImbalance (combine a q) c|)/2)/(m:ℝ) := by
    unfold empirical
    have h := majority_empirical_identity (combine a q)
    rw [←sum_div,sum_sub_distrib,←Nat.cast_sum,cell_count_sum]
    congr 1
    linarith only [h]
  have hEach (a : CellDraw k m) :
      avg (fun q : CoinDraw m=>empirical (fun _=>1) (combine a q)) =
        (∑ c : Cell k, ((occupied c a).card:ℝ)*minority (occupied c a).card)/(m:ℝ) := by
    simp_rw [he]
    rw [avg_div,avg_sum]
    congr 1
    apply sum_congr rfl
    intro c _
    rw [avg_div,avg_sub,avg_const,abs_cell_conditioned,←count_minor]
  unfold majorityTraining expectedEmpirical
  rw [avg_draw]
  simp_rw [hEach,avg_div,avg_sum]

theorem occupied_indicator {k m : ℕ} [NeZero k] (c : Cell k) (S : Finset (Fin m)) :
    avg (fun a : CellDraw k m=>ind (occupied c a=S)) =
       (1/(width k:ℝ))^S.card*(1-1/(width k:ℝ))^(m-S.card) := by
  let P (i : Fin m) (j : Cell k) : Prop := if i∈S then j=c else j≠c
  haveI (i : Fin m) (j : Cell k) : Decidable (P i j) := by unfold P; split <;> infer_instance
  have he (a : CellDraw k m) : ind (occupied c a=S)=∏ i, ind (P i (a i)) := by
    rw [←ind_forall]
    have H : occupied c a=S ↔ ∀ i,P i (a i) := by
      rw [Finset.ext_iff]
      constructor
      · intro h i
        by_cases hi : i∈S
        · simp [P,hi,(mem_filter.mp ((h i).2 hi)).2]
        · have hh : a i≠c := fun ha=>hi ((h i).1 (mem_filter.mpr ⟨mem_univ _,ha⟩))
          simp [P,hi,hh]
      · intro h i
        simp only [occupied,mem_filter,mem_univ,true_and]
        by_cases hi : i∈S
        · have he : a i=c := by simpa [P,hi] using h i
          simp [hi,he]
        · have he : a i≠c := by simpa [P,hi] using h i
          simp [hi,he]
    unfold ind
    by_cases h : occupied c a=S
    · rw [if_pos h,if_pos (H.mp h)]
    · rw [if_neg h,if_neg (fun h'=>h (H.mpr h'))]
  simp_rw [he]
  rw [avg_pi (fun i (x : Cell k)=>ind (P i x))]
  have h (i : Fin m) : avg (fun x : Cell k=>ind (P i x)) =
      if i∈S then 1/(width k:ℝ) else 1-1/(width k:ℝ) := by
    by_cases hi : i∈S
    · simp only [P,hi,if_true]; rw [avg_indicator_single,cell_card]
    · simp only [P,hi,if_false]; exact avg_not_cell c
  simp_rw [h,Finset.prod_ite,prod_const]
  have hS : (univ : Finset (Fin m)).filter (fun i=>i∈S)=S := by ext; simp
  have hC : (univ : Finset (Fin m)).filter (fun i=>i∉S)=univ\S := by ext; simp
  rw [hS,hC,card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin]

theorem occupancy_binomial {k m : ℕ} [NeZero k] (c : Cell k) (g : ℕ→ℝ) :
    avg (fun a : CellDraw k m=>g (occupied c a).card) =
      ∑ j∈Finset.range (m+1), binMass m j (1/(width k:ℝ))*g j := by
  classical
  have h (a : CellDraw k m) :
      g (occupied c a).card=∑ S : Finset (Fin m),g S.card*ind (occupied c a=S) := by
    symm
    rw [sum_eq_single_of_mem (occupied c a) (mem_univ _)]
    · simp [ind]
    · intro S _ he; simp [ind,Ne.symm he]
  simp_rw [h,avg_sum,avg_mul,occupied_indicator]
  have hm : ∀ S∈(univ : Finset (Finset (Fin m))), S.card∈Finset.range (m+1) :=
    fun S _=>mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ))
  rw [←sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl (fun j _=>?_ )
  have hE : ((univ : Finset (Finset (Fin m))).filter (fun S=>S.card=j)) =
      (univ : Finset (Fin m)).powersetCard j := by
    ext S
    simp [mem_powersetCard]
  rw [hE]
  have hInd :
      (∑ S∈(univ:Finset (Fin m)).powersetCard j,
        g S.card*((1/(width k:ℝ))^S.card*(1-1/(width k:ℝ))^(m-S.card))) =
        ∑ _∈(univ:Finset (Fin m)).powersetCard j,
          g j*((1/(width k:ℝ))^j*(1-1/(width k:ℝ))^(m-j)) := by
    apply sum_congr rfl
    intro S hS
    rw [(mem_powersetCard.mp hS).2]
  rw [hInd,sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul,binMass]
  ring

theorem majority_binomial (k m : ℕ) [NeZero k] :
    majorityTraining k (m+1) =
      ∑ j∈Finset.range (m+1), binMass m j (1/(width k:ℝ))*minority (j+1) := by
  let p := (1:ℝ)/(width k:ℝ)
  have hp : 0<p := div_pos zero_lt_one (width_real_pos k)
  have hm : 0<((m+1:ℕ):ℝ) := by positivity
  rw [majority_cell_formula (by omega)]
  simp_rw [occupancy_binomial _ (fun j=>(j:ℝ)*minority j),sum_const,card_univ,cell_card,nsmul_eq_mul]
  rw [sum_range_succ']
  simp only [Nat.cast_succ,Nat.cast_zero,zero_mul,mul_zero,add_zero]
  rw [mul_sum,sum_div]
  refine sum_congr rfl (fun j _=>?_ )
  have he : ((m+1:ℕ).choose (j+1):ℝ)*(j+1:ℝ) =
      (m+1:ℝ)*(m.choose j:ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
  unfold binMass
  rw [Nat.add_sub_add_right,pow_succ]
  let b := (width k:ℝ)
  let C := ((m+1:ℕ).choose (j+1):ℝ)
  let D := (m.choose j:ℝ)
  let h := minority (j+1)
  have hk : 0<b := width_real_pos k
  have hm' : 0<(m+1:ℝ) := by positivity
  change b*(C*((1/b)^j*(1/b))*(1-1/b)^(m-j)*((j+1)*h))/(m+1) =
    D*(1/b)^j*(1-1/b)^(m-j)*h
  calc
    _ = (C*(j+1)/(m+1))*(1/b)^j*(1-1/b)^(m-j)*h := by
      field_simp [hk.ne',hm'.ne']
      <;> ring
    _ = _ := by
      change C*(j+1)=(m+1)*D at he
      rw [he,mul_comm (m+1:ℝ) D,mul_div_cancel_right₀ _ hm'.ne']

#print axioms majority_binomial
end
end EMC
