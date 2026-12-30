import NT.NumberTheory.CoprimeProducts.Covering
import Mathlib.Algebra.BigOperators.Intervals

namespace McNewSetty

open Finset
open scoped BigOperators

variable (p a : ℕ) [NeZero p]

/-- Level j represents modulus p^(j+1). Choices are given as ambient
residues; their canonical projections determine the classes. -/
def towerFiber (c : ℕ → ZMod (p^a)) (j : ℕ) : Finset (ZMod (p^a)) :=
  if h : j<a then
    let d := pow_dvd_pow p (show j+1≤a by omega)
    residueFiber d (ZMod.castHom d (ZMod (p^(j+1))) (c j))
  else ∅

def towerPrefix (c : ℕ → ZMod (p^a)) (k : ℕ) : Finset (ZMod (p^a)) :=
  (range k).biUnion (towerFiber p a c)

theorem towerFiber_congr_at {c d : ℕ → ZMod (p^a)} {j : ℕ} (h : c j=d j) :
    towerFiber p a c j=towerFiber p a d j := by
  simp [towerFiber,h]

theorem mem_towerFiber (c : ℕ → ZMod (p^a)) {j : ℕ} (h : j<a) (x : ZMod (p^a)) :
    x ∈ towerFiber p a c j ↔
      ZMod.castHom (pow_dvd_pow p (Nat.succ_le_of_lt h)) (ZMod (p^(j+1))) x =
        ZMod.castHom (pow_dvd_pow p (Nat.succ_le_of_lt h)) (ZMod (p^(j+1))) (c j) := by
  rw [towerFiber,dif_pos h]
  exact mem_residueFiber _ _ _

theorem towerFiber_card (c : ℕ → ZMod (p^a)) {j : ℕ} (h : j<a) :
    (towerFiber p a c j).card=p^(a-(j+1)) := by
  rw [towerFiber,dif_pos h,residueFiber_card]
  have he : p^(a-(j+1))*p^(j+1)=p^a := by
    rw [← pow_add,Nat.sub_add_cancel (by omega : j+1≤a)]
  rw [← he,Nat.mul_div_cancel _ (NeZero.pos (p^(j+1)))]

theorem mem_towerFiber_self (c : ℕ → ZMod (p^a)) {j : ℕ} (h : j<a) :
    c j ∈ towerFiber p a c j := by
  simp [towerFiber,h]

theorem towerFiber_nested {c d : ℕ → ZMod (p^a)} {i j : ℕ} (hij : i<j) (hj : j<a)
    (hit : ∃ z, z ∈ towerFiber p a c i ∧ z ∈ towerFiber p a d j) :
    towerFiber p a d j ⊆ towerFiber p a c i := by
  have hi : i<a := hij.trans hj
  let h : p^(i+1) ∣ p^(j+1) := pow_dvd_pow p (by omega)
  let k : p^(j+1) ∣ p^a := pow_dvd_pow p (by omega)
  simp only [towerFiber,dif_pos hi,dif_pos hj] at hit ⊢
  exact residueFiber_subset_of_inter h k _ _ hit

theorem mem_towerPrefix (c : ℕ → ZMod (p^a)) (k : ℕ) (x : ZMod (p^a)) :
    x ∈ towerPrefix p a c k ↔ ∃ j<k, x ∈ towerFiber p a c j := by
  simp [towerPrefix]

theorem towerPrefix_succ (c : ℕ → ZMod (p^a)) (k : ℕ) :
    towerPrefix p a c (k+1)=towerFiber p a c k ∪ towerPrefix p a c k := by
  rw [towerPrefix,Finset.range_add_one,Finset.biUnion_insert]
  rfl

private theorem sum_pow_range_lt {b : ℕ} (hb : 2≤b) (n : ℕ) :
    (∑ j ∈ range n, b^j)<b^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    calc
      _ < b^n+b^n := Nat.add_lt_add_right ih _
      _ = b^n*2 := by rw [mul_two]
      _ ≤ _ := Nat.mul_le_mul_left _ hb

theorem towerPrefix_card_lt (hp : 2≤p) (c : ℕ → ZMod (p^a)) (k : ℕ) (hk : k≤a) :
    (towerPrefix p a c k).card<p^a := by
  unfold towerPrefix
  apply Finset.card_biUnion_le.trans_lt
  calc
    (∑ i ∈ range k, (towerFiber p a c i).card)
        = ∑ i ∈ range k, p^(a-(i+1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact towerFiber_card p a c ((Finset.mem_range.mp hi).trans_le hk)
    _ ≤ ∑ i ∈ range a, p^(a-(i+1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hk)
      intros
      exact Nat.zero_le _
    _ = ∑ i ∈ range a, p^(a-1-i) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      omega
    _ = ∑ i ∈ range a, p^i := Finset.sum_range_reflect _ _
    _ < _ := sum_pow_range_lt hp a

theorem towerPrefix_update_at (c : ℕ → ZMod (p^a)) (k : ℕ) (v : ZMod (p^a)) :
    towerPrefix p a (Function.update c k v) k=towerPrefix p a c k := by
  unfold towerPrefix
  apply Finset.biUnion_congr rfl
  intro i hi
  apply towerFiber_congr_at
  exact Function.update_of_ne (Finset.mem_range.mp hi).ne _ _

theorem disjoint_fresh_towerFiber {c : ℕ → ZMod (p^a)} {k : ℕ} (hk : k<a) {x : ZMod (p^a)}
    (hx : x ∉ towerPrefix p a c k) :
    Disjoint (towerFiber p a (Function.update c k x) k) (towerPrefix p a c k) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨i,hi,hzi⟩ := (mem_towerPrefix p a c k z).mp hz'
  apply hx
  apply (mem_towerPrefix p a c k x).mpr
  refine ⟨i,hi,?_⟩
  apply towerFiber_nested p a hi hk ⟨z,hzi,hz⟩
  simpa using mem_towerFiber_self p a (Function.update c k x) hk

/-- Pure prime-power classes can be made pairwise disjoint without losing
any covered residues. A redundant class may be replaced by the class
through a fresh point. -/
theorem tower_normalize_prefix (hp : 2≤p) (orig : ℕ → ZMod (p^a)) (k : ℕ) (hk : k≤a) :
    ∃ c : ℕ → ZMod (p^a), towerPrefix p a orig k ⊆ towerPrefix p a c k ∧
      ∀ i j, i<j → j<k → Disjoint (towerFiber p a c i) (towerFiber p a c j) := by
  induction k with
  | zero =>
    refine ⟨orig,subset_rfl,?_⟩
    intro i j h h'
    omega
  | succ k ih =>
    have hka : k<a := by omega
    obtain ⟨c,hC,hD⟩ := ih (by omega)
    obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
      (s:=towerPrefix p a c k) (t:=(univ : Finset (ZMod (p^a)))) (by simpa only [card_univ,ZMod.card] using towerPrefix_card_lt p a hp c k (by omega))
    have select : ∃ v : ZMod (p^a),
        let c' := Function.update c k v
        Disjoint (towerFiber p a c' k) (towerPrefix p a c k) ∧
          towerFiber p a orig k ⊆ towerFiber p a c' k ∪ towerPrefix p a c k := by
      by_cases he : ∃ z, z ∈ towerFiber p a orig k ∧ z ∈ towerPrefix p a c k
      · obtain ⟨z,hz,hz'⟩ := he
        obtain ⟨i,hi,hzi⟩ := (mem_towerPrefix p a c k z).mp hz'
        exact ⟨x,disjoint_fresh_towerFiber p a hka hx,
          (towerFiber_nested p a hi hka ⟨z,hzi,hz⟩).trans
            (fun y hy => Finset.mem_union_right _ ((mem_towerPrefix p a c k y).mpr ⟨i,hi,hy⟩))⟩
      · refine ⟨orig k,?_⟩
        dsimp only
        rw [towerFiber_congr_at p a (Function.update_self k (orig k) c)]
        exact ⟨Finset.disjoint_left.mpr fun y hy hy' => he ⟨y,hy,hy'⟩,
          Finset.subset_union_left⟩
    obtain ⟨v,hv,hV⟩ := select
    let c' := Function.update c k v
    refine ⟨c',?_,?_⟩
    · rw [towerPrefix_succ,towerPrefix_succ,towerPrefix_update_at]
      exact Finset.union_subset hV (hC.trans Finset.subset_union_right)
    · intro i j hij hj
      have hiNe : i≠k := by omega
      rw [towerFiber_congr_at p a (show c' i=c i from Function.update_of_ne hiNe _ _)]
      by_cases he : j=k
      · subst j
        exact (hv.mono_right
          (fun y hy => (mem_towerPrefix p a c k y).mpr ⟨i,hij,hy⟩)).symm
      · rw [towerFiber_congr_at p a (show c' j=c j from Function.update_of_ne he _ _)]
        exact hD i j hij (by omega)

#print axioms tower_normalize_prefix

end McNewSetty
