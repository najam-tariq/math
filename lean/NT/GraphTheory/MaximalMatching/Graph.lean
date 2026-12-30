import NT.GraphTheory.MaximalMatching.Statement

open Finset

namespace BasteMatching

abbrev Index := Option (Fin 12 × Fin 12)
abbrev Column := Fin 23 ⊕ Bool
abbrev Kind := Fin 24 ⊕ Column
abbrev Vertex := Index × Kind

def hub : Index := none
def group (i : Index) : Fin 12 := (i.map Prod.fst).getD 0

def arc : Index → Index → Prop
  | none, none => False
  | none, some v => v.2 = 0
  | some u, none => u.2 = 0
  | some u, some v => u.1 = v.1 ∧ ¬ (u.2 = 0 ∧ v.2 = 0)

instance : DecidableRel arc := by
  intro i j
  cases i <;> cases j <;> unfold arc <;> infer_instance

theorem arc_symm {u v : Index} (h : arc u v) : arc v u := by
  cases u <;> cases v <;> simp only [arc] at *
  all_goals grind

theorem arc_stays {u v : Index} (h : arc u v) (hu : u ≠ hub) (hv : v ≠ hub) :
    group u = group v := by
  cases u <;> cases v <;> simp_all [arc, group, hub]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem arc_neighbor_card : ∀ u : Index, (univ.filter (arc u)).card = 12 := by decide

def row (i : Index) (r : Fin 24) : Vertex := (i, Sum.inl r)
def col (i : Index) (c : Column) : Vertex := (i, Sum.inr c)
def ordinary (i : Index) (c : Fin 23) : Vertex := col i (Sum.inl c)
def port (i : Index) (b : Bool) : Vertex := col i (Sum.inr b)
def rowSign (r : Fin 24) : Bool := decide (r.val < 12)

def rowAdj (r : Fin 24) : Column → Prop
  | .inl _ => True
  | .inr b => rowSign r = b

instance (r : Fin 24) (c : Column) : Decidable (rowAdj r c) := by
  cases c <;> unfold rowAdj <;> infer_instance

def blockAdj : Vertex → Vertex → Prop
  | (i, .inl r), (j, .inr c) => i = j ∧ rowAdj r c
  | (i, .inr c), (j, .inl r) => i = j ∧ rowAdj r c
  | (i, .inr (.inr a)), (j, .inr (.inr b)) => a ≠ b ∧ arc i j
  | _, _ => False

instance : DecidableRel blockAdj := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  rcases a with r | (c | s) <;> rcases b with r' | (c' | s') <;>
    unfold blockAdj <;> infer_instance

def graph : SimpleGraph Vertex where
  Adj := blockAdj
  symm := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    rcases a with r | (c | s) <;> rcases b with r' | (c' | s') <;>
      simp only [blockAdj] at *
    all_goals first | exact ⟨h.1.symm, h.2⟩ | exact ⟨h.1.symm, arc_symm h.2⟩
  loopless := ⟨by
    rintro ⟨i,a⟩
    rcases a with r | (c | s) <;> simp [blockAdj]⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel blockAdj)

theorem vertex_count : Fintype.card Vertex = 7105 := by norm_num [Vertex, Index, Kind, Column]

theorem blockReach (i : Index) (k : Kind) : graph.Reachable (row i 0) (i,k) := by
  have h₀ : graph.Adj (row i 0) (ordinary i 0) := ⟨rfl, trivial⟩
  rcases k with r | (c | b)
  · exact h₀.reachable.trans (show graph.Adj (ordinary i 0) (row i r) from ⟨rfl, trivial⟩).reachable
  · exact (show graph.Adj (row i 0) (ordinary i c) from ⟨rfl, trivial⟩).reachable
  · cases b
    · have h₁ : graph.Adj (ordinary i 0) (row i 12) := ⟨rfl, trivial⟩
      have h₂ : graph.Adj (row i 12) (port i false) := ⟨rfl, by decide⟩
      exact h₀.reachable.trans (h₁.reachable.trans h₂.reachable)
    · exact (show graph.Adj (row i 0) (port i true) from ⟨rfl, by decide⟩).reachable

theorem blockArc {i j : Index} (h : arc i j) : graph.Reachable (row i 0) (row j 0) := by
  have he : graph.Adj (port i true) (port j false) := ⟨by decide, h⟩
  exact (blockReach i _).trans (he.reachable.trans (blockReach j _).symm)

theorem graph_connected : graph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G := graph)).mpr
  refine ⟨row hub 0, ?_⟩
  rintro ⟨i,k⟩
  have h : graph.Reachable (row hub 0) (row i 0) := by
    cases i with
    | none => exact SimpleGraph.Reachable.refl _
    | some v =>
      have ha : arc hub (some (v.1, 0)) := rfl
      by_cases hv : v.2 = 0
      · exact blockArc (show arc hub (some v) from hv)
      · exact (blockArc ha).trans (blockArc (show arc (some (v.1, 0)) (some v) from
          ⟨rfl, fun a => hv a.2⟩))
  exact h.trans (blockReach i k)

def rowHalf (b : Bool) : Finset (Fin 24) := univ.filter (fun r => rowSign r = b)
theorem rowHalf_card : ∀ b, (rowHalf b).card = 12 := by decide

def allRows (i : Index) : Finset Vertex := univ.image (row i)
def allCols (i : Index) : Finset Vertex := univ.image (col i)
def ordin (i : Index) : Finset Vertex := univ.image (ordinary i)
def half (i : Index) (b : Bool) : Finset Vertex := (rowHalf b).image (row i)
def extNeighbors (i : Index) (b : Bool) : Finset Vertex :=
  (univ.filter (arc i)).image (fun j => port j (!b))

theorem row_injective (i : Index) : Function.Injective (row i) :=
  fun _ _ h => Sum.inl.inj (congrArg Prod.snd h)
theorem col_injective (i : Index) : Function.Injective (col i) :=
  fun _ _ h => Sum.inr.inj (congrArg Prod.snd h)

theorem ordinary_injective (i : Index) : Function.Injective (ordinary i) :=
  fun _ _ h => Sum.inl.inj (col_injective i h)

theorem allRows_card (i : Index) : (allRows i).card = 24 := by
  simp [allRows, Finset.card_image_of_injective _ (row_injective i)]
theorem allCols_card (i : Index) : (allCols i).card = 25 := by
  simp [allCols, Finset.card_image_of_injective _ (col_injective i)]
theorem ordin_card (i : Index) : (ordin i).card = 23 := by
  simp [ordin, Finset.card_image_of_injective _ (ordinary_injective i)]
theorem half_card (i : Index) (b : Bool) : (half i b).card = 12 := by
  rw [half, Finset.card_image_of_injective _ (row_injective i), rowHalf_card]
theorem extNeighbors_card (i : Index) (b : Bool) : (extNeighbors i b).card = 12 := by
  rw [extNeighbors, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    arc_neighbor_card]

theorem row_neighbors (i : Index) (r : Fin 24) :
    graph.neighborFinset (row i r) = insert (port i (rowSign r)) (ordin i) := by
  ext v
  rcases v with ⟨j, r' | (c | b)⟩ <;>
    simp [graph, blockAdj, ordin, row, port, ordinary, col, rowAdj, eq_comm]

theorem ordinary_neighbors (i : Index) (c : Fin 23) :
    graph.neighborFinset (ordinary i c) = allRows i := by
  ext v
  rcases v with ⟨j, r | (c' | b)⟩ <;>
    simp [graph, blockAdj, allRows, ordinary, col, row, rowAdj, eq_comm]

theorem port_neighbors (i : Index) (b : Bool) :
    graph.neighborFinset (port i b) = half i b ∪ extNeighbors i b := by
  ext v
  rcases v with ⟨j, r | (c | b')⟩
  · simp [graph, blockAdj, rowAdj, half, rowHalf, extNeighbors, row, col, port, and_comm, eq_comm]
  · simp [graph, blockAdj, half, extNeighbors, row, port, col]
  · cases b <;> cases b' <;>
      simp [graph, blockAdj, half, extNeighbors, row, col, port]

theorem graph_regular : graph.IsRegularOfDegree 24 := by
  rintro ⟨i,r | (c | b)⟩
  all_goals rw [← graph.card_neighborFinset_eq_degree]
  · change (graph.neighborFinset (row i r)).card = _
    rw [row_neighbors, Finset.card_insert_of_notMem, ordin_card]
    simp [ordin, ordinary, port, col]
  · change (graph.neighborFinset (ordinary i c)).card = _
    rw [ordinary_neighbors, allRows_card]
  · change (graph.neighborFinset (port i b)).card = _
    rw [port_neighbors, Finset.card_union_of_disjoint, half_card, extNeighbors_card]
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hw
    simp [row, port, col] at e

#print axioms graph_connected
#print axioms graph_regular

end BasteMatching
