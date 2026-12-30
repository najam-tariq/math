import NT.NetworkScience.NetworkStability.Sampling

namespace May

open Finset Equiv
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def directed (ι : Type*) [Fintype ι] [DecidableEq ι] : Links ι :=
  univ.filter (fun e=>e.1≠e.2)

@[simp] theorem mem_directed (e : ι×ι) : e∈directed ι ↔ e.1≠e.2 := by
  simp [directed]

theorem edges_directed (p : Perm ι) : edges p⊆directed ι :=
  fun e he=>(mem_directed _).mpr (edges_off_diagonal he)

theorem directed_card : (directed ι).card=Fintype.card ι*(Fintype.card ι-1) := by
  classical
  let D := (univ : Finset ι).map ⟨fun i=>(i,i),fun _ _ h=>congrArg Prod.fst h⟩
  have h : directed ι=(univ : Links ι)\D := by
    ext e
    have he : e∈D ↔ e.1=e.2 := by
      simp only [D,mem_map,mem_univ,true_and,Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨i,hi⟩
        exact (congrArg Prod.fst hi).symm.trans (congrArg Prod.snd hi)
      · intro he
        exact ⟨e.1,Prod.ext rfl he⟩
    simp [he]
  rw [h,card_sdiff_of_subset (subset_univ _)]
  simp [D,Fintype.card_prod,Nat.mul_sub]

def connectance (n d : ℕ) : ℝ := (d:ℝ)/((n-1:ℕ):ℝ)

theorem connectance_nonneg (n d : ℕ) : 0≤connectance n d := by
  unfold connectance; positivity

theorem connectance_le_one {n d : ℕ} (hn : 1<n) (hd : d<n) :
    connectance n d≤1 := by
  have hden : (0:ℝ)<((n-1:ℕ):ℝ) := by exact_mod_cast (show 0<n-1 by omega)
  unfold connectance
  apply (div_le_iff₀ hden).mpr
  simpa only [one_mul] using (show (d:ℝ)≤((n-1:ℕ):ℝ) by exact_mod_cast (show d≤n-1 by omega))

def bernWeight (C : ℝ) (b : Bool) : ℝ := if b then C else 1-C

theorem bernWeight_univ (C : ℝ) : (∑ b : Bool, bernWeight C b)=1 := by
  simp [Fintype.sum_bool,bernWeight]

def bernMask (a : (ι×ι)→Bool) : Links ι :=
  (directed ι).filter (fun e=>a e=true)

def bernoulliLaw (C : ℝ) (hC : 0≤C) (hC' : C≤1) : MaskLaw ι :=
  sourceLaw (fun a : (ι×ι)→Bool => ∏ e, bernWeight C (a e))
    bernMask (fun a=>prod_nonneg (fun e _=>by unfold bernWeight; split <;> linarith))
    (totalProduct (fun (_ : ι×ι)=>bernWeight C) (fun _=>bernWeight_univ C))

theorem bernoulli_inclusion (C : ℝ) (hC : 0≤C) (hC' : C≤1) {E : Links ι}
    (hE : E⊆directed ι) :
    inclusion (bernoulliLaw C hC hC') E=C^E.card := by
  classical
  rw [bernoulliLaw,sourceInclusion]
  have he (a : (ι×ι)→Bool) : E⊆bernMask a ↔ ∀ e, e∈E → a e=true := by
    constructor
    · exact fun h e hi=>(mem_filter.mp (h hi)).2
    · exact fun h e hi=>mem_filter.mpr ⟨hE hi,h e hi⟩
  simp_rw [he]
  rw [productEvent (fun (_ : ι×ι)=>bernWeight C) (fun e b=> e∈E → b=true)]
  have hb (e : ι×ι) : (∑ b : Bool, if e∈E → b=true then bernWeight C b else 0) =
        if e∈E then C else 1 := by
    by_cases h : e∈E <;> simp [h,Fintype.sum_bool,bernWeight]
  simp_rw [hb]
  rw [extended_product E (fun _=>C),prod_const]

theorem bernoulli_cycle (C : ℝ) (hC : 0≤C) (hC' : C≤1) :
    cycleInclusion (bernoulliLaw (ι:=ι) C hC hC') C := by
  intro p
  rw [bernoulli_inclusion C hC hC' (edges_directed p),card_edges]
  rfl

def fixedLaw (d : ℕ) (hd : d<Fintype.card ι) : MaskLaw ι where
  mass := uniformSubsetWeight (directed ι) (Fintype.card ι*d)
  nonneg := uniformSubset_nonneg _ _
  total := uniformSubset_total _ _ (by
    rw [directed_card]
    exact Nat.mul_le_mul_left _ (by omega))

theorem fixedLaw_exact (d : ℕ) (hd : d<Fintype.card ι) {S : Links ι}
    (hS : 0<(fixedLaw d hd).mass S) : S⊆directed ι ∧ S.card=Fintype.card ι*d := by
  change 0<uniformSubsetWeight (directed ι) (Fintype.card ι*d) S at hS
  unfold uniformSubsetWeight at hS
  split at hS
  · exact mem_powersetCard.mp ‹_›
  · exact (lt_irrefl _ hS).elim

theorem exact_count_cycle (d : ℕ) (hd : d<Fintype.card ι) :
    cycleInclusion (fixedLaw (ι:=ι) d hd) (connectance (Fintype.card ι) d) := by
  intro p
  have hm : Fintype.card ι*d≤(directed ι).card := by
    rw [directed_card]
    exact Nat.mul_le_mul_left _ (by omega)
  have h := uniformSubset_bound (edges_directed p) hm
  change (∑ S, if edges p⊆S then uniformSubsetWeight (directed ι) (Fintype.card ι*d) S else 0) ≤ _
  rw [show ((Fintype.card ι*d:ℕ):ℝ)/((directed ι).card:ℝ)=(connectance (Fintype.card ι) d) by
    rw [directed_card]
    push_cast
    unfold connectance
    have h0 : (Fintype.card ι:ℝ)≠0 := by exact_mod_cast (by omega : Fintype.card ι≠0)
    rw [mul_div_mul_left _ _ h0]]
    at h
  change _≤(connectance (Fintype.card ι) d)^degree p
  simpa only [card_edges] using h

def available (i : ι) : Finset ι := univ.erase i

@[simp] theorem available_card (i : ι) : (available i).card=Fintype.card ι-1 := by
  simp [available]

def rowWeight (d : ℕ) (i : ι) (S : Finset ι) : ℝ :=
  uniformSubsetWeight (available i) d S

def rowMask (a : ι→Finset ι) : Links ι :=
  univ.filter (fun e=>e.2∈a e.1)

def independentRows (d : ℕ) (hd : d<Fintype.card ι) : MaskLaw ι :=
  sourceLaw (fun a : ι→Finset ι=>∏ i,rowWeight d i (a i))
    rowMask (fun a=>prod_nonneg (fun i _=>uniformSubset_nonneg _ _ _))
    (totalProduct (rowWeight d) (fun i=>uniformSubset_total _ _ (by rw [available_card]; omega)))

theorem rowMask_inclusion {p : Perm ι} (a : ι→Finset ι) :
    edges p⊆rowMask a ↔ ∀ i, i∈p.support → p.symm i∈a i := by
  constructor
  · intro h i hi
    have hpre : p.symm i∈p.support := p.apply_mem_support.mp (by simpa using hi)
    have he := h (mem_edges.mpr ⟨hpre,p.apply_symm_apply i⟩)
    exact (mem_filter.mp he).2
  · intro h e he
    have hp := mem_edges.mp he
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have hr : e.1∈p.support := hp.2 ▸ p.apply_mem_support.mpr hp.1
    have hx := h e.1 hr
    rw [←hp.2,p.symm_apply_apply] at hx
    simpa only [hp.2] using hx

theorem uniform_one {α : Type*} [Fintype α] [DecidableEq α]
    {U : Finset α} {j : α} (hj : j∈U) {d : ℕ} (hd : 1≤d) (hm : d≤U.card) :
    (∑ S, if j∈S then uniformSubsetWeight U d S else 0)=(d:ℝ)/(U.card:ℝ) := by
  classical
  have h := uniformSubset_event (U:=U) (E:={j}) (singleton_subset_iff.mpr hj) (by simpa using hd)
  simp only [singleton_subset_iff,card_singleton] at h
  rw [h]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : U.card≠0)
  rw [hk]
  have hh : d≤k := by omega
  simpa [Nat.succ_eq_add_one,Nat.add_sub_cancel] using choose_step hh

theorem rows_cycle (d : ℕ) (hd : d<Fintype.card ι) (hd₁ : 1≤d) :
    cycleInclusion (independentRows (ι:=ι) d hd) (connectance (Fintype.card ι) d) := by
  classical
  intro p
  rw [independentRows,sourceInclusion]
  simp_rw [rowMask_inclusion]
  rw [productEvent (rowWeight d) (fun i S => i∈p.support → p.symm i∈S)]
  have hRow (i : ι) :
      (∑ S, if i∈p.support → p.symm i∈S then rowWeight d i S else 0) =
        if i∈p.support then connectance (Fintype.card ι) d else 1 := by
    by_cases hi : i∈p.support
    · rw [if_pos hi]
      simp_rw [hi,true_implies,rowWeight]
      have hne : p.symm i≠i := by
        intro he
        have heq : p i=i := (congrArg p he).symm.trans (p.apply_symm_apply i)
        exact (Equiv.Perm.mem_support.mp hi) heq
      have hm : d≤(available i).card := by rw [available_card]; omega
      rw [uniform_one (by simp [available,hne]) hd₁ hm,available_card]
      rfl
    · simp only [hi,false_implies,if_true,if_false,rowWeight]
      exact uniformSubset_total _ _ (by rw [available_card]; omega)
  simp_rw [hRow]
  rw [show (∏ i, if i∈p.support then connectance (Fintype.card ι) d else 1) =
      ∏ i∈p.support, connectance (Fintype.card ι) d by
    rw [←prod_subset (subset_univ p.support)
      (f:=fun i=>if i∈p.support then connectance (Fintype.card ι) d else 1) (fun i _ h=>if_neg h)]
    exact prod_congr rfl (fun i hi=>if_pos hi),prod_const]
  rfl

def rowOf (S : Links ι) (i : ι) : Finset ι := (S.filter (fun e=>e.1=i)).image Prod.snd

theorem rowOf_mask (a : ι→Finset ι) (i : ι) : rowOf (rowMask a) i=a i := by
  ext j
  simp only [rowOf,rowMask,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨u,v⟩,⟨h,hu⟩,hv⟩
    simp_all
  · exact fun h=>⟨(i,j),⟨h,rfl⟩,rfl⟩

theorem rows_exact (d : ℕ) (hd : d<Fintype.card ι) {S : Links ι}
    (hS : 0<(independentRows d hd).mass S) (i : ι) :
    rowOf S i⊆available i ∧ (rowOf S i).card=d := by
  classical
  have he : ∃ a : ι→Finset ι, rowMask a=S ∧ 0<∏ j, rowWeight d j (a j) := by
    by_contra! hn
    have hh : (∑ a : ι→Finset ι, if rowMask a=S then ∏ j,rowWeight d j (a j) else 0)≤0 := by
      exact sum_nonpos (fun a _=>by split <;> simp_all)
    exact (not_lt_of_ge hh) hS
  obtain ⟨a,rfl,ha⟩ := he
  have hr : a i∈(available i).powersetCard d := by
    by_contra hn
    have hh : rowWeight d i (a i)=0 := if_neg hn
    rw [prod_eq_zero (mem_univ i) hh] at ha
    exact (lt_irrefl _) ha
  rw [rowOf_mask]
  exact mem_powersetCard.mp hr

#print axioms bernoulli_cycle
#print axioms exact_count_cycle
#print axioms rows_cycle
#print axioms rows_exact
end
end May
