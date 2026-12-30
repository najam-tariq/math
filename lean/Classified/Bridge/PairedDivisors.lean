module

public import Witness.PrimitiveScreen

@[expose] public section

/-! A matching of coprime indices. At least one endpoint of every edge must
be absent; charge its smaller reciprocal to the missing divisor mass. -/
namespace HS.AlmostSimple
noncomputable section
namespace PairSieve
open Function

abbrev Edge := ℕ × ℕ

def ends : List Edge → List ℕ
  | [] => []
  | p::t => p.1 :: p.2 :: ends t

def gain (D : ℕ) : List Edge → ℕ
  | [] => 0
  | p::t => D/p.2 + gain D t

def valid (D : ℕ) (bad : ℕ → Bool) (L : List Edge) : Prop :=
  (ends L).Nodup ∧ ∀ p ∈ L, p.1 ∣ D ∧ p.2 ∣ D ∧ p.1 ≤ p.2 ∧
    1 < p.1 ∧ bad p.1 = false ∧ bad p.2 = false

instance (D : ℕ) (bad : ℕ → Bool) (L : List Edge) : Decidable (valid D bad L) := by
  unfold valid
  infer_instance

theorem endpoints {e : Edge} {L : List Edge} (h : e ∈ L) :
    e.1 ∈ ends L ∧ e.2 ∈ ends L := by
  induction L with
  | nil => simp at h
  | cons p L ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp [ends]
    · obtain ⟨hu,hv⟩ := ih h
      simp [ends,hu,hv]

#print axioms endpoints

theorem bound {D limit : ℕ} {bad : ℕ → Bool} {fs : List Edge}
    (hf : ∀ pe ∈ fs, pe.1.Prime) (hs : factorValue fs = D)
    {L : List Edge} (hv : valid D bad L)
    {X : Finset ℕ} (hx : X ⊆ D.divisors)
    (hb : ∀ i ∈ excluded D limit bad, D/i ∉ X)
    (hp : ∀ p ∈ L, D/p.1 ∉ X ∨ D/p.2 ∉ X) :
    X.sum id + gain D L + prefixTotal D bad limit ≤ factorSigma fs := by
  induction L generalizing X with
  | nil =>
    rw [gain,add_zero,← prefix_exact]
    exact residual_bound hf hs hx hb
  | cons p L ih =>
    obtain ⟨hn,h⟩ := hv
    rw [ends,List.nodup_cons,List.nodup_cons] at hn
    obtain ⟨ha,hb',hle,_,hna,hnb⟩ := h p List.mem_cons_self
    have ht : valid D bad L := ⟨hn.2.2, fun e he => h e (List.mem_cons_of_mem _ he)⟩
    have he : ∃ k, k ∣ D ∧ k ∉ ends L ∧ bad k = false ∧ D/k ∉ X ∧ D/p.2 ≤ D/k := by
      rcases hp p List.mem_cons_self with hl | hr
      · refine ⟨p.1,ha,fun a => hn.1 (List.mem_cons_of_mem _ a),hna,hl,?_⟩
        exact Nat.div_le_div_left hle (by have := (h p List.mem_cons_self).2.2.2.1; omega)
      · exact ⟨p.2,hb',hn.2.1,hnb,hr,le_rfl⟩
    obtain ⟨k,hk,hout,hbk,hkX,hgain⟩ := he
    have hd : 0 < D := hs ▸ factorValue_pos hf
    have inj {d : ℕ} (hdd : d ∣ D) (hkd : D/d = D/k) : d = k :=
      (complementary_divisor hd hdd).2.2.symm.trans
        ((congrArg (D/·) hkd).trans (complementary_divisor hd hk).2.2)
    let Y := insert (D/k) X
    have hy : Y ⊆ D.divisors :=
      Finset.insert_subset (complementary_divisor hd hk).1 hx
    have hby : ∀ i ∈ excluded D limit bad, D/i ∉ Y := by
      intro i hi hm
      rcases Finset.mem_insert.mp hm with hm|hm
      · have hh := (Finset.mem_filter.mp hi).2
        exact Bool.false_ne_true (hbk.symm.trans ((congrArg bad
          (inj (Nat.dvd_of_mod_eq_zero hh.1) hm)).symm.trans hh.2))
      · exact hb i hi hm
    have hpy : ∀ e ∈ L, D/e.1 ∉ Y ∨ D/e.2 ∉ Y := by
      intro e he
      have hv' := ht.2 e he
      have hfresh {d : ℕ} (hh : d ∣ D) (hh' : d ∈ ends L) (hne : D/d ∉ X) : D/d ∉ Y := by
        intro hd'
        rcases Finset.mem_insert.mp hd' with hq|hq
        · exact hout (inj hh hq ▸ hh')
        · exact hne hq
      exact (hp e (List.mem_cons_of_mem _ he)).imp
        (hfresh hv'.1 (endpoints he).1) (hfresh hv'.2.1 (endpoints he).2)
    have ho := ih ht hy hby hpy
    unfold Y at ho
    rw [Finset.sum_insert hkX,id_eq] at ho
    rw [gain, ← add_assoc, add_comm (X.sum id)]
    exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hgain le_rfl) le_rfl) le_rfl) ho

#print axioms bound


def check (D a : ℕ) (extra : Bool) (fs L : List Edge) : Prop :=
  valid D (fun k => decide (k<a)) L ∧
  (∀ p ∈ L, Nat.Coprime p.1 p.2 ∨ (extra = true ∧ p = (58,60))) ∧
  factorSigma fs < D + gain D L + prefixTotal D (fun k => decide (k<a)) a

instance (D a : ℕ) (extra : Bool) (fs L : List Edge) : Decidable (check D a extra fs L) := by
  unfold check
  infer_instance

variable {G : Type} [Group G] [Finite G]
def noPair (G : Type) [Group G] : Prop :=
  ∀ H K : Subgroup G, H.index = 58 → K.index = 60 →
    ∀ g k : G, ∃ x, g⁻¹*x ∈ H ∧ k⁻¹*x ∈ K


theorem partition {n : ℕ} (H : Fin n → Subgroup G) (g : Fin n → G)
    (hp : ∀ x : G, ∃! i : Fin n, (g i)⁻¹*x ∈ H i)
    {D a : ℕ} (hd : Nat.card G ∣ D) (hl : ∀ i, a ≤ (H i).index)
    {fs L : List Edge} {extra : Bool} (hf : ∀ pe ∈ fs, pe.1.Prime)
    (hs : factorValue fs = D) (hv : check D a extra fs L)
    (hcase : extra = true → noPair G) :
    ∃ i j, i ≠ j ∧ (H i).index = (H j).index := by
  by_contra! h
  let X := Finset.univ.image fun i => D / (H i).index
  have hpos : 0 < D := hs ▸ factorValue_pos hf
  have ha i := (H i).index_dvd_card.trans hd
  have hm i := complementary_divisor hpos (ha i)
  have he (i j : Fin n) (hij : (H i).index = (H j).index) : i = j :=
    by_contra fun hne => h _ _ hne hij
  have hj : Injective (fun i => D / (H i).index) := by
    intro i j eq
    exact he _ _ ((hm i).2.2.symm.trans ((congrArg (D / ·) eq).trans (hm j).2.2))
  have hsub : X ⊆ D.divisors := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (hm i).1
  have entry {k : ℕ} (hk : k ∣ D) (hkX : D/k ∈ X) : ∃ i, (H i).index = k := by
    obtain ⟨i,_,heq⟩ := Finset.mem_image.mp hkX
    exact ⟨i,(hm i).2.2.symm.trans ((congrArg (D/·) heq).trans (complementary_divisor hpos hk).2.2)⟩
  have sb : ∀ i ∈ excluded D a (fun k => decide (k<a)), D/i ∉ X := by
    intro i hi hh
    obtain ⟨hj,hr,_⟩ := Finset.mem_filter.mp hi
    obtain ⟨j,rfl⟩ := entry (Nat.dvd_of_mod_eq_zero hr) hh
    exact (Nat.not_lt.mpr (hl j)) (Finset.mem_range.mp hj)
  have sep : ∀ p ∈ L, D/p.1 ∉ X ∨ D/p.2 ∉ X := by
    intro p hmem
    obtain ⟨h1,h2,_,h3,_⟩ := hv.1.2 p hmem
    by_contra! hc
    obtain ⟨i,hi⟩ := entry h1 hc.1
    obtain ⟨j,hj'⟩ := entry h2 hc.2
    have hab := hv.2.1 p hmem
    have hne : i ≠ j := by
      rintro rfl
      have hh := hi.symm.trans hj'
      rcases hab with hco|⟨_,heq⟩
      · rw [←hh] at hco
        exact (ne_of_gt h3) (by simpa [Nat.Coprime] using hco)
      · rw [heq] at hh; contradiction
    have hinter : ∃ x, (g i)⁻¹*x ∈ H i ∧ (g j)⁻¹*x ∈ H j := by
      rcases hab with hab|⟨hext,rfl⟩
      · exact cosets_intersect_of_coprime_indices _ _ (by rw [hi,hj']; exact hab) _ _
      · exact hcase hext _ _ hi hj' _ _
    obtain ⟨x,hx,hy⟩ := hinter
    exact partition_disjoint_mem H g hp hne hx hy
  have hbound := bound hf hs hv.1 hsub sb sep
  unfold X at hbound
  rw [Finset.sum_image hj.injOn] at hbound
  simp only [id_eq,scaled_sum H g hp hd] at hbound
  exact (not_lt_of_ge hbound) hv.2.2
#print axioms partition


theorem extension (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (r : AtlasRow) (hs : Nat.card N = r.size) (hq : Nat.card (G ⧸ N) ∣ 2)
    {a : ℕ} {L : List Edge} {extra : Bool}
    (ha : ∀ i ∈ List.range a, ¬ possibleMaximal r.size i (r.doubledFactors.map Prod.fst))
    (hv : check (r.size*2) a extra r.doubledFactors L)
    (hN : extra = true → noPair N) (hG : extra = true → noPair G) :
    CosetIndexRepetition G := by
  have hd : Nat.card G ∣ r.size*2 := by
    rw [← hs,← N.card_mul_index]
    exact Nat.mul_dvd_mul_left _ hq
  obtain ⟨he,hf,_⟩ := of_decide_eq_true r.arithmetic
  have hm := floor_of_maximal hs ha
  have hn' : CosetIndexRepetition N := by
    intro n hn H g hp
    exact partition H g hp (dvd_of_mul_right_eq 2 (by rw [hs]))
      (fun i => hm _ (part_is_proper hn H g hp i)) hf he hv hN
  intro n hn H g hp
  by_cases hw : ∃ i, N ≤ H i
  · obtain ⟨i,hi⟩ := hw
    have h1 := Subgroup.one_lt_index_of_ne_top (part_is_proper hn H g hp i)
    have h2 : N.index ≤ 2 := Nat.le_of_dvd (by decide) hq
    have h3 := Subgroup.index_antitone hi
    have heq : N = H i := hi.eq_of_not_lt fun hlt => by
      have := Subgroup.index_strictAnti hlt
      omega
    exact repetition_of_index_two_part_general hn H g hp i (by omega) (heq ▸ hn')
  push Not at hw
  apply partition H g hp hd _ hf he hv hG
  intro i
  apply (cell_cutoff N hm _ (hw i)).trans
  apply Nat.le_of_mul_le_mul_left _ (row_pos N (H i))
  rw [row_mul_index,mul_comm _ (cell N (H i))]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd Nat.card_pos (row_dvd N (H i)))

#print axioms extension

end PairSieve
end

end HS.AlmostSimple
