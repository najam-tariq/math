import NT.Shared.Graffiti422.Pattern

open Finset

namespace W422

def rootRoom {k : ℕ} {q t : Fin k → ℕ} (hq : ∀ i, 2 ≤ q i) (ht : ∀ i, 0 < t i)
    (i : Fin k) : Room q t := ⟨i, ⟨0, by have h := hq i; omega⟩, ⟨0, ht i⟩⟩

def zeroPattern {k : ℕ} {q : Fin k → ℕ} (hq : ∀ i, 2 ≤ q i) : Pattern q :=
  fun i => ⟨0, by have h := hq i; omega⟩

private def flipClass {n : ℕ} (hn : 2 ≤ n) (a : Fin n) : Fin n :=
  if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

private theorem flipClass_ne {n : ℕ} (hn : 2 ≤ n) (a : Fin n) : flipClass hn a ≠ a := by
  intro e
  have h := congrArg Fin.val e
  by_cases hv : a.val = 0 <;> simp [flipClass, hv] at h
  omega

/-- Each pattern reaches every clique, and each clique is internally complete. -/
theorem patternGraph_connected {k : ℕ} {q t : Fin k → ℕ} (hk : 0 < k)
    (hq : ∀ i, 2 ≤ q i) (ht : ∀ i, 0 < t i) : (patternGraph q t).Connected := by
  let G := patternGraph q t
  let z := zeroPattern hq
  have hr : ∀ v : Room q t, G.Reachable (Sum.inr z) (Sum.inl v) := by
    intro v
    let w : Room q t := ⟨v.1, ⟨1, by have h := hq v.1; omega⟩, ⟨0, ht v.1⟩⟩
    have hzw : G.Adj (Sum.inr z) (Sum.inl w) := by
      intro h
      have hn : (1 : ℕ) = 0 := congrArg Fin.val h
      omega
    by_cases h : w = v
    · exact h ▸ hzw.reachable
    · exact hzw.reachable.trans (show G.Adj (Sum.inl w) (Sum.inl v) from ⟨rfl, h⟩).reachable
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G:=G)).mpr
  refine ⟨Sum.inr z, fun v => ?_⟩
  cases v with
  | inl v => exact hr v
  | inr x =>
    let i : Fin k := ⟨0,hk⟩
    let w : Room q t := ⟨i, flipClass (hq i) (x i), ⟨0,ht i⟩⟩
    exact (hr w).trans (show G.Adj (Sum.inl w) (Sum.inr x) from flipClass_ne (hq i) (x i)).reachable

noncomputable def roomVertices {k : ℕ} (q t : Fin k → ℕ) : Finset (Vertex q t) := by
  classical exact univ.image Sum.inl

/-- Every independent set of room vertices uses distinct clique indices. -/
theorem independent_rooms_bound {k : ℕ} {q t : Fin k → ℕ} (hk : 0 < k)
    (S : Finset (Vertex q t)) (hS : S ⊆ roomVertices q t)
    (hi : Independent (patternGraph q t) S) : S.card ≤ k := by
  classical
  let idx : Vertex q t → Fin k := Sum.elim Sigma.fst (fun _ => ⟨0,hk⟩)
  have hinj : Set.InjOn idx (S : Set (Vertex q t)) := by
    intro x hx y hy h
    have hx' : x ∈ roomVertices q t := hS hx
    have hy' : y ∈ roomVertices q t := hS hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy'
    by_contra hn
    exact hi _ hx _ hy hn ⟨h, fun hab => hn (congrArg Sum.inl hab)⟩
  have hc := Finset.card_le_card_of_injOn idx (t := (univ : Finset (Fin k)))
    (fun _ _ => Finset.mem_univ _) hinj
  simpa using hc

noncomputable def alphaOn {V : Type*} (G : SimpleGraph V) (R : Finset V) : ℕ := by
  classical exact (R.powerset.filter (Independent G)).sup Finset.card

noncomputable def idomNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, Independent G S ∧ Dominating G S ∧ S.card = n}

theorem pattern_alpha_rooms {k : ℕ} {q t : Fin k → ℕ} (hk : 0 < k)
    (hq : ∀ i, 2 ≤ q i) (ht : ∀ i, 0 < t i) :
    alphaOn (patternGraph q t) (roomVertices q t) = k := by
  classical
  let root : Fin k → Vertex q t := fun i => Sum.inl (rootRoom hq ht i)
  let S : Finset (Vertex q t) := univ.image root
  have hinj : Function.Injective root := by
    intro i j h
    exact (congrArg Sigma.fst (Sum.inl.inj h))
  have hcard : S.card = k := by simp [S, Finset.card_image_of_injective _ hinj]
  have hS : S ⊆ roomVertices q t := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨rootRoom hq ht i, Finset.mem_univ _, rfl⟩
  have hInd : Independent (patternGraph q t) S := by
    intro v hv w hw hn ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    have hh : i = j := (show relation (root i) (root j) from ha).1
    exact hn (congrArg root hh)
  unfold alphaOn
  refine le_antisymm (Finset.sup_le ?_) ?_
  · intro A hA
    obtain ⟨hsub, hi⟩ := Finset.mem_filter.mp hA
    exact independent_rooms_bound hk A (Finset.mem_powerset.mp hsub) hi
  · calc
      k = S.card := hcard.symm
      _ ≤ _ := Finset.le_sup (f:=Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hInd⟩)

@[simp] theorem inl_mem_roomVertices {k : ℕ} {q t : Fin k → ℕ} (v : Room q t) :
    (Sum.inl v : Vertex q t) ∈ roomVertices q t := by
  classical
  exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩

@[simp] theorem inr_not_mem_roomVertices {k : ℕ} {q t : Fin k → ℕ} (x : Pattern q) :
    (Sum.inr x : Vertex q t) ∉ roomVertices q t := by
  classical
  intro h
  obtain ⟨v, _, e⟩ := Finset.mem_image.mp h
  simp at e

theorem induced_bot_on_patterns {k : ℕ} {q t : Fin k → ℕ}
    (S : Finset (Vertex q t)) (hs : ∀ v ∈ S, v ∉ roomVertices q t) :
    (patternGraph q t).induce (S : Set (Vertex q t)) = ⊥ := by
  ext a b
  have ha := hs a.val a.property
  have hb := hs b.val b.property
  change relation a.val b.val ↔ False
  rcases a with ⟨a, ha'⟩
  rcases b with ⟨b, hb'⟩
  cases a <;> cases b <;> simp_all [relation]

/-- An exact independent dominating set using one class-zero vertex from
each room, and the all-zero pattern. -/
theorem pattern_idom_exact {k : ℕ} {q t : Fin k → ℕ} (hq : ∀ i, 2 ≤ q i)
    (ht : ∀ i, 0 < t i) : idomNumber (patternGraph q t) = k+1 := by
  classical
  let G := patternGraph q t
  let root : Fin k → Vertex q t := fun i => Sum.inl (rootRoom hq ht i)
  let z : Vertex q t := Sum.inr (zeroPattern hq)
  let L : Finset (Vertex q t) := univ.image root
  let S : Finset (Vertex q t) := insert z L
  have hroot : Function.Injective root := by
    intro i j h
    exact congrArg Sigma.fst (Sum.inl.inj h)
  have hz : z ∉ L := by
    intro h
    obtain ⟨i, _, e⟩ := Finset.mem_image.mp h
    simp [root, z] at e
  have hcard : S.card = k+1 := by
    simp [S, L, Finset.card_insert_of_notMem hz, Finset.card_image_of_injective _ hroot]
  have hin (i) : root i ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hinz : z ∈ S := Finset.mem_insert_self _ _
  have hi : Independent G S := by
    intro v hv w hw hn ha
    rcases Finset.mem_insert.mp hv with rfl | hv <;>
      rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hn rfl
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      exact (show (rootRoom hq ht j).2.1 ≠ zeroPattern hq j from ha) rfl
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact (show (rootRoom hq ht i).2.1 ≠ zeroPattern hq i from ha) rfl
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      have hj : i = j := (show relation (root i) (root j) from ha).1
      exact hn (congrArg root hj)
  have hd : Dominating G S := by
    intro v
    by_cases hv : v ∈ S
    · exact Or.inl hv
    right
    cases v with
    | inl v =>
      refine ⟨root v.1, hin v.1, ?_⟩
      exact ⟨rfl, fun he => hv ((congrArg Sum.inl he).symm ▸ hin v.1)⟩
    | inr x =>
      have hx : x ≠ zeroPattern hq := fun e => hv (e.symm ▸ hinz)
      have hh : ∃ i : Fin k, x i ≠ zeroPattern hq i := by
        by_contra hn
        apply hx
        funext i
        by_contra he
        exact hn ⟨i,he⟩
      obtain ⟨i, hi⟩ := hh
      exact ⟨root i, hin i, fun e => hi e.symm⟩
  have hmem : k+1 ∈ {n : ℕ | ∃ T : Finset (Vertex q t), Independent G T ∧ Dominating G T ∧ T.card = n} :=
    ⟨S, hi, hd, hcard⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  obtain ⟨T, hTi, hTd, hTc⟩ := Nat.sInf_mem ⟨_,hmem⟩
  have h := patternGraph_idom_lower hq T hTi hTd
  rw [hTc] at h
  exact h

#print axioms patternGraph_connected
#print axioms pattern_alpha_rooms
#print axioms pattern_idom_exact

end W422
