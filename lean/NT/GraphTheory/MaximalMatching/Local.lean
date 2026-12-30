import NT.GraphTheory.MaximalMatching.Accounting
import NT.GraphTheory.MaximalMatching.Graph

open Finset

namespace BasteMatching

abbrev Mate := Vertex → Vertex

@[simp] theorem row_mem_allRows (i : Index) (r : Fin 24) : row i r ∈ allRows i :=
  Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩

@[simp] theorem col_mem_allCols (i : Index) (c : Column) : col i c ∈ allCols i :=
  Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩

@[simp] theorem col_not_mem_allRows (i j : Index) (c : Column) :
    col j c ∉ allRows i := by simp [allRows, col, row]

def freeRows (f : Mate) (i : Index) : Finset Vertex := (allRows i).filter (fun v => f v = v)
def freeCols (f : Mate) (i : Index) : Finset Vertex := (allCols i).filter (fun v => f v = v)

def crosses (f : Mate) (i : Index) (b : Bool) : Prop :=
  ∃ j, f (port i b) = port j (!b)

noncomputable def bit (p : Prop) : ℕ := by classical exact if p then 1 else 0

noncomputable def boolSelect (p : Bool → Prop) : Finset Bool := by
  classical exact univ.filter p

@[simp] theorem mem_boolSelect (p : Bool → Prop) (b : Bool) : b ∈ boolSelect p ↔ p b := by
  classical simp [boolSelect]

theorem boolSelect_card (p : Bool → Prop) :
    (boolSelect p).card = bit (p true) + bit (p false) := by
  classical
  have h : (univ : Finset Bool) = {true, false} := by decide
  unfold boolSelect bit
  rw [h]
  by_cases hp : p true <;> by_cases hm : p false <;> simp [Finset.filter_insert, Finset.filter_singleton, hp, hm]

theorem port_injective (i : Index) : Function.Injective (port i) :=
  fun _ _ h => Sum.inr.inj (col_injective i h)

theorem crossings_nonfixed {f : Mate} {i : Index} {b : Bool} (h : crosses f i b) :
    f (port i b) ≠ port i b := by
  obtain ⟨j, hj⟩ := h
  rw [hj]
  cases b <;> simp [port, col]

theorem crossings_not_row {f : Mate} {i : Index} {b : Bool} (h : crosses f i b) :
    f (port i b) ∉ allRows i := by
  obtain ⟨j,hj⟩ := h
  rw [hj]
  exact col_not_mem_allRows i j _

theorem mate_of_row_is_col {f : Mate} (hf : ValidMate graph f) (i : Index) (r : Fin 24)
    (hn : f (row i r) ≠ row i r) : f (row i r) ∈ allCols i := by
  have ha := hf.adjacent _ hn
  rcases h : f (row i r) with ⟨j, r' | c⟩
  · rw [h] at ha
    exact (show False from ha).elim
  · rw [h] at ha
    have he : i = j := (show i = j ∧ rowAdj r c from ha).1
    subst j
    exact col_mem_allCols i c

theorem mate_of_col_classification {f : Mate} (hf : ValidMate graph f) (i : Index) (c : Column)
    (hn : f (col i c) ≠ col i c) :
    f (col i c) ∈ allRows i ∨ ∃ b, c = Sum.inr b ∧ crosses f i b := by
  have ha := hf.adjacent _ hn
  rcases h : f (col i c) with ⟨j, r | (c' | s)⟩
  · rw [h] at ha
    have he : i = j := (show i = j ∧ rowAdj r c from ha).1
    subst j
    exact Or.inl (row_mem_allRows i r)
  · rw [h] at ha
    cases c <;> exact (show False from ha).elim
  · rw [h] at ha
    cases c with
    | inl c => exact (show False from ha).elim
    | inr b =>
      have hbs : b ≠ s := (show b ≠ s ∧ arc i j from ha).1
      have hs : s = !b := by cases b <;> cases s <;> simp_all
      subst s
      exact Or.inr ⟨b, rfl, j, h⟩

/-- Local row-column counting: internal matched rows and columns are bijective;
the only other used columns are the externally matched ports. -/
theorem block_balance {f : Mate} (hf : ValidMate graph f) (i : Index) :
    (freeCols f i).card + bit (crosses f i true) + bit (crosses f i false) =
      (freeRows f i).card + 1 := by
  classical
  let KR := (allRows i).filter (fun v => f v ≠ v)
  let KC := (allCols i).filter (fun v => f v ∈ allRows i)
  let E := (boolSelect (crosses f i)).image (port i)
  have image_eq : KR.image f = KC := by
    ext v
    constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hr, hn⟩ := Finset.mem_filter.mp hu
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_filter.mpr ⟨mate_of_row_is_col hf i r hn,
        by rw [hf.involutive]; exact row_mem_allRows _ _⟩
    · intro hv
      obtain ⟨hc, hr⟩ := Finset.mem_filter.mp hv
      have hne : f v ≠ v := by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hc
        intro h
        rw [h] at hr
        exact col_not_mem_allRows _ _ _ hr
      refine Finset.mem_image.mpr ⟨f v, Finset.mem_filter.mpr ⟨hr, ?_⟩, hf.involutive v⟩
      rw [hf.involutive]
      exact Ne.symm hne
  have hmatched : KR.card = KC.card := by
    rw [← image_eq, Finset.card_image_of_injective _ hf.involutive.injective]
  have hrows : (freeRows f i).card + KR.card = 24 := by
    rw [← allRows_card i]
    exact Finset.card_filter_add_card_filter_not _
  have hE : E.card = bit (crosses f i true) + bit (crosses f i false) := by
    rw [Finset.card_image_of_injective _ (port_injective i), boolSelect_card]
  have hpart : (freeCols f i ∪ KC) ∪ E = allCols i := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact (Finset.mem_filter.mp h).1
        · exact (Finset.mem_filter.mp h).1
      · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
        exact col_mem_allCols _ _
    · intro hc
      by_cases hf' : f v = v
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inl (Finset.mem_filter.mpr ⟨hc,hf'⟩))))
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hc
        rcases mate_of_col_classification hf i c hf' with hr | ⟨b,rfl,hb⟩
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inr (Finset.mem_filter.mpr ⟨col_mem_allCols _ _,hr⟩))))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
            ⟨b,(mem_boolSelect _ _).mpr hb,rfl⟩))
  have hdis : Disjoint (freeCols f i) KC := by
    apply Finset.disjoint_left.mpr
    intro v hv hk
    obtain ⟨hcv,hfv⟩ := Finset.mem_filter.mp hv
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hcv
    have h := (Finset.mem_filter.mp hk).2
    rw [hfv] at h
    exact col_not_mem_allRows _ _ _ h
  have hdisE : Disjoint (freeCols f i ∪ KC) E := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨b,hbe,rfl⟩ := Finset.mem_image.mp hw
    have hb := (mem_boolSelect _ _).mp hbe
    rcases Finset.mem_union.mp hv with h | h
    · exact crossings_nonfixed hb (Finset.mem_filter.mp h).2
    · exact crossings_not_row hb (Finset.mem_filter.mp h).2
  have hcols := congrArg Finset.card hpart
  simp only [Finset.card_union_of_disjoint hdisE, Finset.card_union_of_disjoint hdis,
    allCols_card, hE, ← hmatched] at hcols
  omega

theorem port_exclusion {f : Mate} (i : Index) (b : Bool) :
    bit (f (port i b) = port i b) + bit (crosses f i b) ≤ 1 := by
  classical
  by_cases h : crosses f i b
  · simp [bit, h, crossings_nonfixed h]
  · simp [bit, h]
    split <;> omega

theorem freePort_count {f : Mate} (i : Index) :
    bit (f (port i true) = port i true) + bit (f (port i false) = port i false) ≤
      (freeCols f i).card := by
  classical
  let U := (boolSelect fun b => f (port i b) = port i b).image (port i)
  have hc : U.card = bit (f (port i true) = port i true) +
      bit (f (port i false) = port i false) := by
    dsimp only [U]
    rw [Finset.card_image_of_injective _ (port_injective i), boolSelect_card]
  rw [← hc]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_filter.mpr ⟨col_mem_allCols i _, (mem_boolSelect _ _).mp hb⟩

theorem freeCols_subset_missedPort {f : Mate} (hf : ValidMate graph f)
    {i : Index} {r : Fin 24} (hfree : f (row i r) = row i r) :
    freeCols f i ⊆ {port i (!rowSign r)} := by
  intro v hv
  obtain ⟨hcv,hfv⟩ := Finset.mem_filter.mp hv
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hcv
  have hn := hf.uncoveredIndependent _ _ hfree hfv
  cases c with
  | inl c => exact (hn ⟨rfl,trivial⟩).elim
  | inr b =>
    have h : rowSign r ≠ b := fun e => hn ⟨rfl,e⟩
    have he : b = !rowSign r := by
      cases hs : rowSign r <;> cases b <;> simp_all
    simp [port, he]

theorem if_freeRow_few_cols {f : Mate} (hf : ValidMate graph f) (i : Index)
    (hr : 0 < (freeRows f i).card) : (freeCols f i).card ≤ 1 := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hr
  obtain ⟨hvr,hvf⟩ := Finset.mem_filter.mp hv
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hvr
  simpa using Finset.card_le_card (freeCols_subset_missedPort hf hvf)

theorem if_freeRow_cols_are_ports {f : Mate} (hf : ValidMate graph f) (i : Index)
    (hr : 0 < (freeRows f i).card) :
    (freeCols f i).card = bit (f (port i true) = port i true) +
      bit (f (port i false) = port i false) := by
  classical
  refine le_antisymm ?_ (freePort_count i)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hr
  obtain ⟨hvr,hvf⟩ := Finset.mem_filter.mp hv
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hvr
  let U := (boolSelect fun b => f (port i b) = port i b).image (port i)
  have h : freeCols f i ⊆ U := by
    intro u hu
    have he := Finset.mem_singleton.mp (freeCols_subset_missedPort hf hvf hu)
    subst u
    exact Finset.mem_image.mpr ⟨!rowSign r,(mem_boolSelect _ _).mpr (Finset.mem_filter.mp hu).2,rfl⟩
  have hc := Finset.card_le_card h
  dsimp only [U] at hc
  rwa [Finset.card_image_of_injective _ (port_injective i), boolSelect_card] at hc

#print axioms block_balance
#print axioms if_freeRow_few_cols

end BasteMatching
