import NT.NetworkScience.NetworkStability.Placement
import NT.NetworkScience.NetworkStability.Stability

namespace May

open Matrix Finset
open scoped BigOperators

noncomputable section

abbrev Species (K d : ℕ) := Fin K × Fin (d+1)

def bridgeRow {K d : ℕ} (c : Bool) (a : Species K d) : Prop :=
  c=true ∧ a.2=0 ∧ a.1.val+1<K

instance {K d : ℕ} (c : Bool) (a : Species K d) : Decidable (bridgeRow c a) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def blockPosition {K d : ℕ} (c : Bool) (a b : Species K d) : Prop :=
  (a.1=b.1 ∧ a.2≠b.2 ∧ ¬ (bridgeRow c a ∧ b.2=1)) ∨
    (bridgeRow c a ∧ b.1.val=a.1.val+1 ∧ b.2=0)

instance {K d : ℕ} (c : Bool) (a b : Species K d) : Decidable (blockPosition c a b) := by
  unfold blockPosition
  infer_instance

def blockMask (K d : ℕ) (c : Bool) : Links (Species K d) :=
  univ.filter (fun e=>blockPosition c e.1 e.2)

@[simp] theorem mem_blockMask {K d : ℕ} (c : Bool) (a b : Species K d) :
    (a,b)∈blockMask K d c ↔ blockPosition c a b := by simp [blockMask]

theorem bridge_position {K d : ℕ} (k : Fin K) (h : k.val+1<K) :
    (((k,0),(⟨k.val+1,h⟩,0)) : Species K d×Species K d)∈blockMask K d true := by
  rw [mem_blockMask]
  exact Or.inr ⟨⟨rfl,rfl,h⟩,rfl,rfl⟩

theorem blockMask_forward {K d : ℕ} {c : Bool} {a b : Species K d}
    (h : b.1<a.1) : (a,b)∉blockMask K d c := by
  intro hi
  have h' := (mem_blockMask _ _ _).mp hi
  rcases h' with ⟨hEq,_,_⟩|⟨_,hEq,_⟩
  · exact (ne_of_lt h) hEq.symm
  · change b.1.val<a.1.val at h
    omega

def keptColumns {K d : ℕ} (c : Bool) (a : Species K d) : Finset (Fin (d+1)) :=
  if bridgeRow c a then (available a.2).erase 1 else available a.2

theorem kept_card {K d : ℕ} (hd : 1≤d) (c : Bool) (a : Species K d) :
    (keptColumns c a).card = if bridgeRow c a then d-1 else d := by
  unfold keptColumns
  split
  · next h =>
    have hne : (1:Fin (d+1))≠0 := by
      intro he
      have h' := congrArg Fin.val he
      simp [Fin.val_one, Nat.mod_eq_of_lt (show 1<d+1 by omega)] at h'
    have ha : (1:Fin (d+1))∈available a.2 := by simp [available,h.2.1,hne]
    rw [card_erase_of_mem ha,available_card]
    simp
  · rw [available_card]
    simp

def witnessTargets {K d : ℕ} (c : Bool) (a : Species K d) : Finset (Species K d) :=
  if h : bridgeRow c a then
    insert (⟨a.1.val+1,h.2.2⟩,0)
      ((keptColumns c a).map ⟨fun j=>(a.1,j),fun _ _ he=>congrArg Prod.snd he⟩)
  else (keptColumns c a).map ⟨fun j=>(a.1,j),fun _ _ he=>congrArg Prod.snd he⟩

theorem mem_inside_columns {K d : ℕ} (c : Bool) (a : Species K d) (j : Fin (d+1)) :
    j∈keptColumns c a ↔ a.2≠j ∧ ¬ (bridgeRow c a ∧ j=1) := by
  unfold keptColumns
  by_cases h : bridgeRow c a
  · simp [h,available,ne_comm,and_comm]
  · simp [h,available,ne_comm]

set_option maxHeartbeats 900000 in
theorem witnessTargets_eq {K d : ℕ} (c : Bool) (a : Species K d) :
    witnessTargets c a=rowOf (blockMask K d c) a := by
  classical
  ext b
  have hrow : b∈rowOf (blockMask K d c) a ↔ (a,b)∈blockMask K d c := by
    simp only [rowOf,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨⟨x,y⟩,⟨h,he⟩,he'⟩
      simp_all
    · exact fun h=>⟨(a,b),⟨h,rfl⟩,rfl⟩
  rw [hrow,mem_blockMask]
  have hmap :
      b∈(keptColumns c a).map ⟨fun j=>(a.1,j),fun _ _ he=>congrArg Prod.snd he⟩ ↔
        a.1=b.1 ∧ b.2∈keptColumns c a := by
    simp only [mem_map,Function.Embedding.coeFn_mk,Prod.mk.injEq]
    constructor
    · rintro ⟨j,hj,he⟩
      have h₁ := congrArg (fun p : Species K d=>p.1) he
      have h₂ : j=b.2 := congrArg (fun p : Species K d=>p.2) he
      exact ⟨h₁,h₂ ▸ hj⟩
    · exact fun ⟨h,hj⟩=>⟨b.2,hj,Prod.ext h rfl⟩
  unfold witnessTargets
  by_cases h : bridgeRow c a
  · rw [dif_pos h,mem_insert,hmap,mem_inside_columns]
    have hbridge : b=(⟨a.1.val+1,h.2.2⟩,0) ↔ b.1.val=a.1.val+1 ∧ b.2=0 := by
      rw [Prod.ext_iff,Fin.ext_iff]
    simp only [blockPosition,h,true_and,hbridge,or_comm]
  · rw [dif_neg h,hmap,mem_inside_columns]
    simp [blockPosition,h]

theorem block_rows_exact {K d : ℕ} (hd : 1≤d) (c : Bool) (a : Species K d) :
    (rowOf (blockMask K d c) a).card=d := by
  rw [←witnessTargets_eq]
  unfold witnessTargets
  by_cases h : bridgeRow c a
  · rw [dif_pos h,card_insert_of_notMem,card_map,kept_card hd]
    · simp [h]; omega
    · intro hmem
      obtain ⟨j,_,he⟩ := mem_map.mp hmem
      have hbad := congrArg (fun z : Species K d=>z.1.val) he
      change a.1.val=a.1.val+1 at hbad
      omega
  · rw [dif_neg h,card_map,kept_card hd,if_neg h]

def activeFloor (d : ℕ) (c : Bool) : ℕ := if c then d-1 else d

theorem kept_floor {K d : ℕ} (hd : 1≤d) (c : Bool) (a : Species K d) :
    activeFloor d c≤(keptColumns c a).card := by
  rw [kept_card hd]
  by_cases h : bridgeRow c a
  · have h' : c=true := h.1
    rw [if_pos h]
    simp [h',activeFloor]
  · simp only [if_neg h,activeFloor]
    split <;> omega

def goodAt {K d : ℕ} (s : ℝ) (k : Fin K) (x : WeightSample (Species K d)) : Prop :=
  ∀ i j : Fin (d+1), i≠j → 2*s < x ((k,i),(k,j))

theorem block_entry {K d : ℕ} (c : Bool) (x : WeightSample (Species K d))
    (k : Fin K) (i j : Fin (d+1)) :
    block (weighted (blockMask K d c) x) k i j =
      if j∈keptColumns c (k,i) then x ((k,i),(k,j)) else 0 := by
  change weighted (blockMask K d c) x (k,i) (k,j) = _
  unfold weighted
  have he : ((k,i)≠(k,j) ∧ ((k,i),(k,j))∈blockMask K d c) ↔
      j∈keptColumns c (k,i) := by
    rw [mem_blockMask,mem_inside_columns]
    simp [blockPosition]
  by_cases h : j∈keptColumns c (k,i)
  · rw [if_pos (he.mpr h),if_pos h]
  · rw [if_neg (fun h'=>h (he.mp h')),if_neg h]

theorem good_block_notStable {K d : ℕ} (hd : 2≤d) {s : ℝ} (hs : 0<s)
    (c : Bool) (hf : 1<2*s*(activeFloor d c:ℝ))
    (x : WeightSample (Species K d)) (k : Fin K) (h : goodAt s k x) :
    ¬Stable (weighted (blockMask K d c) x) := by
  let B := weighted (blockMask K d c) x
  let A := block B k
  have hA (i j : Fin (d+1)) : A i j =
      if j∈keptColumns c (k,i) then x ((k,i),(k,j)) else 0 :=
    block_entry c x k i j
  have h₀ : nonnegativeMatrix A := by
    intro i j
    rw [hA]
    split
    · have hn := (mem_inside_columns c (k,i) j).mp ‹_›
      linarith [h i j hn.1]
    · norm_num
  have hR (i : Fin (d+1)) : 2*s*(activeFloor d c:ℝ)≤∑ j,A i j := by
    have he := sum_le_sum (s:=univ) (fun j _=>show
        (if j∈keptColumns c (k,i) then 2*s else 0)≤A i j from by
      rw [hA]
      split
      · next hj => simpa [hj] using (h i j ((mem_inside_columns c (k,i) j).mp hj).1).le
      · next hj => simp [hj])
    rw [←sum_filter] at he
    have hu : (univ : Finset (Fin (d+1))).filter (fun j=>j∈keptColumns c (k,i))=
        keptColumns c (k,i) := by ext; simp
    rw [hu,sum_const,nsmul_eq_mul] at he
    have hz : (activeFloor d c:ℝ)≤((keptColumns c (k,i)).card:ℝ) := by
      exact_mod_cast kept_floor (by omega) c (k,i)
    have hh := mul_le_mul_of_nonneg_right hz (by positivity : 0≤2*s)
    nlinarith only [hh,he]
  let M := A+1
  have hDiag (i : Fin (d+1)) : 0<M i i := by
    change 0<A i i+(1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) i i
    simp
    linarith [h₀ i i]
  have hPos (i j : Fin (d+1)) (hne : ¬(i=0 ∧ j=1)) : 0<M i j := by
    by_cases hij : i=j
    · subst j; exact hDiag i
    · change 0<A i j+(1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) i j
      rw [hA,if_pos ((mem_inside_columns c (k,i) j).mpr ⟨hij,fun he=>hne ⟨he.1.2.1,he.2⟩⟩)]
      simp [Matrix.one_apply,hij]
      linarith [h i j hij]
  have hM : nonnegativeMatrix M := by
    intro i j
    have hi : 0≤(1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) i j := by
      rw [Matrix.one_apply]; split <;> norm_num
    exact add_nonneg (h₀ i j) hi
  have hSq : positiveMatrix (M*M) := by
    intro i j
    have hs' : ∃ k : Fin (d+1), 0<M i k*M k j := by
      by_cases hm : i=0 ∧ j=1
      · let w : Fin (d+1) := ⟨2,by omega⟩
        have hw0 : w≠0 := by intro he; have hh := congrArg Fin.val he; contradiction
        have hw1 : w≠1 := by
          intro he
          have hh := congrArg Fin.val he
          change 2=(1:Fin (d+1)).val at hh
          simp [Fin.val_one,Nat.mod_eq_of_lt (show 1<d+1 by omega)] at hh
        exact ⟨w,mul_pos (hPos _ _ (fun h=>hw1 h.2)) (hPos _ _ (fun h=>hw0 h.1))⟩
      · exact ⟨i,mul_pos (hDiag i) (hPos i j hm)⟩
    obtain ⟨w,hw⟩ := hs'
    change 0 < ∑ l, M i l*M l j
    exact hw.trans_le (single_le_sum (fun l _=>mul_nonneg (hM i l) (hM l j)) (mem_univ _))
  have hu := unstable_of_row_sums h₀ hSq hf hR
  unfold Stable at hu
  push Not at hu
  obtain ⟨z,hz,hzne⟩ := hu
  intro hAll
  have htri (a b : Species K d) (ht : b.1<a.1) : B a b=0 := by
    unfold B weighted
    simp [blockMask_forward ht]
  exact (not_lt_of_ge hzne) (hAll z (root_of_block_root htri k z hz))

#print axioms good_block_notStable
#print axioms block_rows_exact
end
end May
