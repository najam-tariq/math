import NT.StatisticsAndLearning.Interpolation.Cells

namespace EMC

open Finset
open scoped BigOperators

noncomputable section

def expectedEmpirical {k m : ℕ} (h : Fin m→ℝ) : ℝ :=
  avg (fun a : Draw k m=>empirical h a)

theorem mistake_le_clashes {k m : ℕ} {h : Fin m→ℝ} (hpos : ∀ i, 0<h i)
    (a : Draw k m) (i : Fin m) :
    empiricalMistake h a i ≤ ∑ j∈(univ : Finset (Fin m)).erase i, ind (clash (a i) (a j)) := by
  classical
  by_cases hbad : ∃ j∈(univ : Finset (Fin m)).erase i, clash (a i) (a j)
  · obtain ⟨j,hj,hc⟩ := hbad
    have h := single_le_sum (f:=fun j=>ind (clash (a i) (a j)))
      (fun j _=>ind_nonneg _) hj
    have h₁ : ind (clash (a i) (a j))=1 := if_pos hc
    exact (ind_le_one _).trans (h₁ ▸ h)
  · have hc (j : Fin m) (hE : (a j).1=(a i).1) :
        good (a j).2=good (a i).2 := by
      by_contra hh
      have hji : j≠i := fun he=>hh (congrArg (fun i=>good (a i).2) he)
      exact hbad ⟨j,mem_erase.mpr ⟨hji,mem_univ _⟩,hE.symm,Ne.symm hh⟩
    have hr := relativeScore_correct hpos a i hc
    have hz : empiricalMistake h a i=0 := by simp [empiricalMistake,ind,hr]
    rw [hz]
    exact sum_nonneg (fun _ _=>ind_nonneg _)

theorem training_upper {k m : ℕ} [NeZero k] (hm : 0<m) {h : Fin m→ℝ}
    (hpos : ∀ i, 0<h i) :
    expectedEmpirical (k:=k) h ≤ (3*((m-1:ℕ):ℝ))/(8*(width k:ℝ)) := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hEach (i : Fin m) :
      avg (fun a : Draw k m=>empiricalMistake h a i)≤3*((m-1:ℕ):ℝ)/(8*(width k:ℝ)) := by
    have h := avg_mono (fun a : Draw k m=>mistake_le_clashes hpos a i)
    rw [avg_sum] at h
    refine h.trans ?_
    have hsum :
        (∑ j ∈ (univ : Finset (Fin m)).erase i,
          avg (fun a : Draw k m=>ind (clash (a i) (a j)))) =
          ∑ j∈(univ : Finset (Fin m)).erase i, 3/(8*(width k:ℝ)) :=
      sum_congr rfl (fun j hj=>clash_avg (Ne.symm (mem_erase.mp hj).1))
    rw [hsum,sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring_nf
    exact le_rfl
  unfold expectedEmpirical empirical
  rw [avg_div,avg_sum]
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun i _=>hEach i)) hmR.le).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ hmR.ne']

theorem independent_sum_variance {α : Type*} [Fintype α] [Nonempty α] (m : ℕ)
    (f : α→ℝ) :
    avg (fun a : Fin m→α=>(∑ i, (f (a i)-avg f))^2) =
        (m:ℝ)*(avg (fun x=>(f x)^2)-(avg f)^2) := by
  let g := fun x=>f x-avg f
  have Hg : avg g=0 := by unfold g; rw [avg_sub,avg_const,sub_self]
  have hSq : avg (fun x=>(g x)^2)=avg (fun x=>(f x)^2)-(avg f)^2 := by
    unfold g
    simp_rw [sub_sq,avg_add,avg_sub,avg_right_mul,avg_const]
    rw [avg_mul]
    ring
  have hExpand (a : Fin m→α) :
      (∑ i, g (a i))^2=∑ i : Fin m, ∑ j : Fin m, g (a i)*g (a j) := by
    rw [pow_two,sum_mul]
    exact sum_congr rfl (fun _ _=>mul_sum _ _ _)
  change avg (fun a : Fin m→α=>(∑ i, g (a i))^2)=_
  simp_rw [hExpand,avg_sum]
  have hOne (i : Fin m) :
      ∑ j : Fin m, avg (fun a : Fin m→α=>g (a i)*g (a j)) =
        avg (fun x=>(g x)^2) := by
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simpa [pow_two] using avg_coord i (fun x=>g x*g x)
    · intro j _ hj
      rw [avg_two (Ne.symm hj),Hg,zero_mul]
  simp_rw [hOne,hSq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def labelImbalance {k m : ℕ} (a : Draw k m) (c : Cell k) : ℝ :=
  ∑ i, contribution c (a i)

theorem expected_imbalance_abs {k m : ℕ} [NeZero k] (c : Cell k) :
    avg (fun a : Draw k m=>|labelImbalance a c|)≤
      (m:ℝ)/(2*(width k:ℝ))+Real.sqrt ((m:ℝ)/(width k:ℝ)) := by
  let b := (width k:ℝ)
  let μ := (m:ℝ)/(2*b)
  have hb : 0<b := width_real_pos k
  have hμ : 0≤μ := by dsimp [μ]; positivity
  let r (a : Draw k m) := labelImbalance a c-μ
  have he (a : Draw k m) :
      r a=∑ i, (contribution c (a i)-avg (contribution c)) := by
    unfold r labelImbalance
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      contribution_avg]
    dsimp [μ,b]
    ring
  have hVar : (avg fun a=> (r a)^2)≤(m:ℝ)/b := by
    simp_rw [he]
    rw [independent_sum_variance,contribution_sq_avg,contribution_avg]
    calc
      _ ≤ (m:ℝ)*(1/b) := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)
      _ = _ := by ring
  have hA : avg (fun a=>|r a|)≤Real.sqrt ((m:ℝ)/b) :=
    (avg_sq_bound r).trans (Real.sqrt_le_sqrt hVar)
  have hp (a : Draw k m) : |labelImbalance a c|≤μ+|r a| := by
    have h : labelImbalance a c=μ+r a := by unfold r; ring
    rw [h]
    simpa [abs_of_nonneg hμ] using abs_add_le μ (r a)
  have H := avg_mono hp
  rw [avg_add,avg_const] at H
  linarith only [H,hA]

theorem mismatch_eq (b g : Bool) :
    2*ind (b≠g)=1-sgn b*sgn g := by
  cases b <;> cases g <;> norm_num [ind,sgn]

theorem signed_le_abs (b : Bool) (x : ℝ) : sgn b*x≤|x| := by
  cases b
  · simpa [sgn] using neg_le_abs x
  · simpa [sgn] using le_abs_self x

theorem empirical_lower_pointwise {k m : ℕ} (h : Fin m→ℝ) (a : Draw k m) :
    (m:ℝ)-(∑ c : Cell k, |labelImbalance a c|)≤2*(∑ i, empiricalMistake h a i) := by
  let p (c : Cell k) := relativePrediction c (relativeScore h a c)
  have hMove (i : Fin m) :
      sgn (p (a i).1)*sgn (good (a i).2)=∑ c : Cell k, sgn (p c)*contribution c (a i) := by
    symm
    rw [sum_eq_single_of_mem (a i).1 (mem_univ _)]
    · simp [contribution,inCell,ind]
    · intro c _ hne
      simp [contribution,inCell,ind,Ne.symm hne]
  have hOne (i : Fin m) :
      2*empiricalMistake h a i=1-∑ c : Cell k, sgn (p c)*contribution c (a i) := by
    change 2*ind (p (a i).1≠good (a i).2)=_
    rw [mismatch_eq,hMove]
  rw [mul_sum]
  simp_rw [hOne,sum_sub_distrib]
  rw [sum_comm (s:=(univ : Finset (Fin m))) (t:=(univ : Finset (Cell k)))]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,←mul_sum]
  exact sub_le_sub_left (sum_le_sum (fun c _=>signed_le_abs (p c) (labelImbalance a c))) _

theorem training_large_lower {k m : ℕ} [NeZero k] {h : Fin m→ℝ} (hm : 16*width k≤m) :
    1/8≤expectedEmpirical (k:=k) h := by
  let b := (width k:ℝ)
  let r := (m:ℝ)
  have hb : 0<b := width_real_pos k
  have hmb : 16*b≤r := by dsimp [b,r]; exact_mod_cast hm
  have hr : 0<r := by linarith
  have hroot : 4≤Real.sqrt (r/b) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    norm_num
    exact (le_div_iff₀ hb).2 hmb
  have hsmall : b*Real.sqrt (r/b)≤r/4 := by
    have hR := Real.sq_sqrt (show 0≤r/b by positivity)
    have hh := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg (r/b))
    have hR' : (Real.sqrt (r/b))^2*b=r := by rw [hR,div_mul_cancel₀ _ hb.ne']
    have hh' := mul_le_mul_of_nonneg_right hh hb.le
    change 4*Real.sqrt (r/b)*b ≤ Real.sqrt (r/b)*Real.sqrt (r/b)*b at hh'
    nlinarith only [hh',hR']
  have he := avg_mono (fun a : Draw k m=>empirical_lower_pointwise h a)
  rw [avg_sub,avg_const,avg_sum,avg_mul,avg_sum] at he
  have hAbs : (∑ c : Cell k, avg (fun a : Draw k m=>|labelImbalance a c|))≤
      r/2+b*Real.sqrt (r/b) := by
    have h := sum_le_sum (fun c (_ : c∈(univ:Finset (Cell k)))=>expected_imbalance_abs (m:=m) c)
    rw [sum_const,card_univ,cell_card,nsmul_eq_mul] at h
    change _≤b*(r/(2*b)+Real.sqrt (r/b)) at h
    refine h.trans ?_
    have hE : b*(r/(2*b)+Real.sqrt (r/b))=r/2+b*Real.sqrt (r/b) := by
      field_simp [hb.ne']
    rw [hE]
  unfold expectedEmpirical empirical
  rw [avg_div,avg_sum]
  apply (le_div_iff₀ hr).mpr
  change (1:ℝ)/8*r ≤ _
  linarith only [he,hAbs,hsmall]

#print axioms training_upper
#print axioms training_large_lower
end
end EMC
