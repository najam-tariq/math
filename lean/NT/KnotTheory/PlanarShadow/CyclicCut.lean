import NT.KnotTheory.PlanarShadow.Flat

namespace Kauffman.Flat

/-- The positively oriented arc from a to b contains no other endpoint,
including at its ends. For distinct circle points p,a,b, the open arc
contains p exactly when their ordered triple has turn 1. -/
def CyclicGap (a b : ℕ) (s : String) : Prop :=
  a ≠ b ∧ ∀ p ∈ ends s, p ≠ a ∧ p ≠ b ∧ turn a p b ≠ 1

/-- Make the endpoint k the start of the linear numbering. The labels
are in [0,n); the circle can have unused labels. -/
def rotateIndex (n k x : ℕ) : ℕ :=
  if k ≤ x then x-k else x+(n-k)

lemma rotateIndex_self (n k : ℕ) : rotateIndex n k k = 0 := by
  simp [rotateIndex]

lemma rotateIndex_injectiveOn {n k : ℕ} (hk : k<n) :
    Set.InjOn (rotateIndex n k) {x | x<n} := by
  intro a ha b hb h
  change a<n at ha
  change b<n at hb
  unfold rotateIndex at h
  split at h <;> split at h <;> omega

def cutPrefix (k x : ℕ) : ℤ := if k ≤ x then 0 else 1

lemma cmp_rotateIndex {n k x y : ℕ} (hk : k<n) (hx : x<n) (hy : y<n) :
    cmp (rotateIndex n k x) (rotateIndex n k y) =
      cmp x y-2*(cutPrefix k x-cutPrefix k y) := by
  unfold cmp rotateIndex cutPrefix
  by_cases hx₁ : k ≤ x <;> by_cases hy₁ : k ≤ y <;>
    simp only [hx₁,hy₁,if_true,if_false] <;>
    split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem turn_rotateIndex {n k x y z : ℕ} (hk : k<n) (hx : x<n) (hy : y<n) (hz : z<n) :
    turn (rotateIndex n k x) (rotateIndex n k y) (rotateIndex n k z) = turn x y z := by
  simp only [turn,cmp_rotateIndex hk hx hy,cmp_rotateIndex hk hy hz,cmp_rotateIndex hk hz hx]
  ring

theorem cyclicGap_iff_interior (a b : ℕ) (s : String) :
    CyclicGap a b s ↔ a ≠ b ∧ ∀ p ∈ ends s,
      p ≠ a ∧ p ≠ b ∧ cyclicInterior a b p=false := by
  have hh (p : ℕ) (h₁ : a ≠ b) (h₂ : p ≠ a) (h₃ : p ≠ b) :
      (turn a p b ≠ 1 ↔ cyclicInterior a b p=false) := by
    obtain ha | ha := lt_or_gt_of_ne h₁ <;>
      obtain hb | hb := lt_or_gt_of_ne h₂ <;>
      obtain hc | hc := lt_or_gt_of_ne h₃ <;>
      simp [turn,cmp,cyclicInterior,ha,hb,hc,not_lt_of_ge ha.le,not_lt_of_ge hb.le,
        not_lt_of_ge hc.le] <;> omega
  constructor <;> (intro h; refine ⟨h.1,?_⟩; intro p hp)
  · obtain ⟨ha,hb,ht⟩ := h.2 p hp
    exact ⟨ha,hb,(hh p h.1 ha hb).mp ht⟩
  · obtain ⟨ha,hb,ht⟩ := h.2 p hp
    exact ⟨ha,hb,(hh p h.1 ha hb).mpr ht⟩

theorem rotateIndex_lt_of_arc_avoids_cut {n k a b : ℕ}
    (hk : k<n) (ha : a<n) (hb : b<n) (hne : a≠b)
    (h : k=a ∨ (k≠a ∧ k≠b ∧ turn a k b≠1)) :
    rotateIndex n k a < rotateIndex n k b := by
  let f := rotateIndex n k
  have hab : f a≠f b := fun h => hne (rotateIndex_injectiveOn hk ha hb h)
  cases h with
  | inl h =>
    subst k
    change rotateIndex n a a < rotateIndex n a b
    rw [rotateIndex_self]
    have hn : rotateIndex n a a≠rotateIndex n a b := hab
    rw [rotateIndex_self] at hn
    omega
  | inr h =>
    obtain ⟨hka,hkb,ht⟩ := h
    have h₁ : 0<f a := by
      have hf : f a ≠ f k := fun h => hka (rotateIndex_injectiveOn hk ha hk h).symm
      change f a ≠ rotateIndex n k k at hf
      rw [rotateIndex_self] at hf
      omega
    have h₂ : 0<f b := by
      have hf : f b ≠ f k := fun h => hkb (rotateIndex_injectiveOn hk hb hk h).symm
      change f b ≠ rotateIndex n k k at hf
      rw [rotateIndex_self] at hf
      omega
    change f a<f b
    by_contra! hba
    have hp : f b<f a := lt_of_le_of_ne hba hab.symm
    have he := turn_rotateIndex hk ha hk hb
    change turn (f a) (rotateIndex n k k) (f b) = _ at he
    rw [rotateIndex_self] at he
    apply ht
    rw [← he,turn,cmp_neg (f a) 0,cmp_pos h₁,cmp_pos h₂,cmp_pos hp]
    decide

lemma mem_ends_mapArrow {f : ℕ→ℕ} {s : String} {x : ℕ} :
    x∈ends (s.map (mapArrow f)) ↔ ∃ y ∈ ends s, f y=x := by
  simp only [ends,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,hh⟩
    simp [mapArrow] at hh
    exact hh.elim (fun h => ⟨e.1,⟨e,he,by simp⟩,h.symm⟩)
      (fun h => ⟨e.2,⟨e,he,by simp⟩,h.symm⟩)
  · rintro ⟨y,⟨e,he,hy⟩,rfl⟩
    refine ⟨mapArrow f e,⟨e,he,rfl⟩,?_⟩
    simp at hy
    rcases hy with h|h <;> simp [mapArrow,h]

theorem CyclicGap.to_gap {n k a b : ℕ} {s : String}
    (h : CyclicGap a b s) (hk : k<n) (ha : a<n) (hb : b<n)
    (hS : ∀ x∈ends s, x<n)
    (hab : rotateIndex n k a < rotateIndex n k b) :
    Gap (rotateIndex n k a) (rotateIndex n k b) (s.map (mapArrow (rotateIndex n k))) := by
  let f := rotateIndex n k
  refine ⟨hab.ne,?_⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_ends_mapArrow.mp hx
  obtain ⟨hna,hnb,ht⟩ := h.2 p hp
  have hna' : f p≠f a := fun h => hna (rotateIndex_injectiveOn hk (hS p hp) ha h)
  have hnb' : f p≠f b := fun h => hnb (rotateIndex_injectiveOn hk (hS p hp) hb h)
  rw [min_eq_left hab.le,max_eq_right hab.le]
  by_contra! hn
  have h₁ : f a<f p := lt_of_le_of_ne hn.1 hna'.symm
  have h₂ : f p<f b := lt_of_le_of_ne hn.2 hnb'
  have he := turn_rotateIndex hk ha (hS p hp) hb
  apply ht
  rw [← he,turn,cmp_pos h₁,cmp_pos h₂,cmp_neg (f b) (f a),cmp_pos hab]
  decide

theorem exists_bound_ends (s : String) : ∃ n, ∀ x∈ends s, x<n := by
  use (ends s).sum+1
  intro x hx
  exact Nat.lt_succ_of_le (List.le_sum_of_mem hx)

theorem rotate_homotopic (s : String) {n k : ℕ} (hk : k<n)
    (hs : ∀ x∈ends s, x<n) :
    Homotopic s (s.map (mapArrow (rotateIndex n k))) := by
  apply Relation.EqvGen.rel
  apply Move.relabel
  · exact fun x hx y hy => rotateIndex_injectiveOn hk (hs x hx) (hs y hy)
  · intro a ha b hb c hc
    exact turn_rotateIndex hk (hs a ha) (hs b hb) (hs c hc)

end Kauffman.Flat
