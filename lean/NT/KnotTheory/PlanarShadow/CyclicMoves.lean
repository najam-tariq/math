import NT.KnotTheory.PlanarShadow.CyclicCut

namespace Kauffman.Flat

def BoundedEnds (n : ℕ) (s : String) : Prop := ∀ x∈ends s, x<n

@[simp] lemma boundedEnds_nil (n : ℕ) : BoundedEnds n [] := by
  simp [BoundedEnds,ends]

@[simp] lemma boundedEnds_cons (n a b : ℕ) (s : String) :
    BoundedEnds n ((a,b)::s) ↔ a<n ∧ b<n ∧ BoundedEnds n s := by
  simp [BoundedEnds,ends,or_imp,forall_and,eq_comm]

@[simp] lemma boundedEnds_append (n : ℕ) (s t : String) :
    BoundedEnds n (s++t) ↔ BoundedEnds n s ∧ BoundedEnds n t := by
  simp [BoundedEnds,ends,List.flatMap_append,or_imp,forall_and]

theorem Gap.symm {a b : ℕ} {s : String} (h : Gap a b s) : Gap b a s := by
  simpa only [Gap,ne_comm,min_comm,max_comm] using h

theorem CyclicGap.cut {a b n k : ℕ} {s : String} (h : CyclicGap a b s)
    (hk : k<n) (ha : a<n) (hb : b<n) (hs : BoundedEnds n s)
    (hc : k=a ∨ k∈ends s) :
    rotateIndex n k a < rotateIndex n k b ∧
    Gap (rotateIndex n k a) (rotateIndex n k b) (s.map (mapArrow (rotateIndex n k))) := by
  have hl := rotateIndex_lt_of_arc_avoids_cut hk ha hb h.1 (hc.imp_right (h.2 k))
  exact ⟨hl,h.to_gap hk ha hb hs hl⟩

/-- The two arcs in a signed Reidemeister II move may each be read in
either direction when specifying their names. -/
def ShortArc (a b : ℕ) (s : String) : Prop := CyclicGap a b s ∨ CyclicGap b a s

theorem ShortArc.cut {a b n k : ℕ} {s : String} (h : ShortArc a b s)
    (hk : k<n) (ha : a<n) (hb : b<n) (hs : BoundedEnds n s)
    (hc : k∈ends s) :
    Gap (rotateIndex n k a) (rotateIndex n k b) (s.map (mapArrow (rotateIndex n k))) :=
  h.elim (fun hh => (hh.cut hk ha hb hs (Or.inr hc)).2)
    (fun hh => (hh.cut hk hb ha hs (Or.inr hc)).2.symm)

theorem move_of_cut {n k : ℕ} {s t : String} (hk : k<n)
    (hs : BoundedEnds n s) (ht : BoundedEnds n t)
    (h : Move (s.map (mapArrow (rotateIndex n k))) (t.map (mapArrow (rotateIndex n k)))) :
    Homotopic s t :=
  Relation.EqvGen.trans _ _ _ (rotate_homotopic s hk hs)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h)
      (Relation.EqvGen.symm _ _ (rotate_homotopic t hk ht)))

/-- A cyclic Reidemeister I move is an elementary string homotopy after
a cut at the first endpoint of its short arc. -/
theorem cyclicCurl {a b : ℕ} {s : String} (h : CyclicGap a b s) :
    Homotopic s ((a,b)::s) := by
  obtain ⟨n,hn⟩ := exists_bound_ends ((a,b)::s)
  obtain ⟨ha,hb,hs⟩ := (boundedEnds_cons n a b s).mp hn
  apply move_of_cut ha hs hn
  exact Move.curl (h.cut ha ha hb hs (Or.inl rfl)).2

theorem cyclicBigon {a A b B : ℕ} {s : String}
    (ha : ShortArc a A ((b,B)::s)) (hb : ShortArc b B ((a,A)::s)) :
    Homotopic s ([(a,b),(B,A)]++s) := by
  obtain ⟨n,hn⟩ := exists_bound_ends ((a,A)::(b,B)::s)
  have hall : a<n ∧ A<n ∧ b<n ∧ B<n ∧ BoundedEnds n s := by
    simpa only [boundedEnds_cons] using (show BoundedEnds n _ from hn)
  obtain ⟨hnA,hnA',hnB,hnB',hs⟩ := hall
  have ht : BoundedEnds n ([(a,b),(B,A)]++s) := by
    change BoundedEnds n ((a,b)::(B,A)::s)
    simp [hnA,hnA',hnB,hnB',hs]
  have hcast (k : ℕ) (hk : k<n) (hin : k∈ends ((a,A)::s))
      (hA : Gap (rotateIndex n k a) (rotateIndex n k A)
        (((b,B)::s).map (mapArrow (rotateIndex n k)))) :
      Homotopic s ([(a,b),(B,A)]++s) := by
    have hB := hb.cut hk hnB hnB' ((boundedEnds_cons ..).mpr ⟨hnA,hnA',hs⟩) hin
    exact move_of_cut hk hs ht (Move.bigon hA hB)
  rcases ha with ha | ha
  · exact hcast a hnA (by simp [ends])
      (ha.cut hnA hnA hnA' ((boundedEnds_cons ..).mpr ⟨hnB,hnB',hs⟩) (Or.inl rfl)).2
  · exact hcast A hnA' (by simp [ends])
      (ha.cut hnA' hnA' hnA ((boundedEnds_cons ..).mpr ⟨hnB,hnB',hs⟩) (Or.inl rfl)).2.symm

theorem cyclicTriangle {a A b B c C : ℕ} {s : String}
    (ha : CyclicGap a A ([(b,B),(c,C)]++s))
    (hb : CyclicGap b B ([(c,C),(a,A)]++s))
    (hc : CyclicGap c C ([(a,A),(b,B)]++s)) :
    Homotopic (triangleBefore a A b B c C++s) (triangleAfter a A b B c C++s) := by
  obtain ⟨n,hn⟩ := exists_bound_ends ((a,A)::(b,B)::(c,C)::s)
  have hbounds : a<n ∧ A<n ∧ b<n ∧ B<n ∧ c<n ∧ C<n ∧ BoundedEnds n s := by
    simpa only [boundedEnds_cons] using (show BoundedEnds n _ from hn)
  obtain ⟨hna,hnA,hnb,hnB,hnc,hnC,hs⟩ := hbounds
  have hbox {x X y Y : ℕ} (hx : x<n) (hX : X<n) (hy : y<n) (hY : Y<n) :
      BoundedEnds n ([(x,X),(y,Y)]++s) :=
    (boundedEnds_cons ..).mpr ⟨hx,hX,(boundedEnds_cons ..).mpr ⟨hy,hY,hs⟩⟩
  have ha' := ha.cut hna hna hnA (hbox hnb hnB hnc hnC) (Or.inl rfl)
  have hb' := hb.cut hna hnb hnB (hbox hnc hnC hna hnA) (Or.inr (by simp [ends]))
  have hc' := hc.cut hna hnc hnC (hbox hna hnA hnb hnB) (Or.inr (by simp [ends]))
  have hstart : BoundedEnds n (triangleBefore a A b B c C++s) := by
    change BoundedEnds n ((A,b)::(B,c)::(C,a)::s)
    simp [hnA,hnb,hnB,hnc,hnC,hna,hs]
  have hend : BoundedEnds n (triangleAfter a A b B c C++s) := by
    change BoundedEnds n ((a,B)::(b,C)::(c,A)::s)
    simp [hna,hnB,hnb,hnC,hnc,hnA,hs]
  exact move_of_cut hna hstart hend (Move.triangle ha'.1 hb'.1 hc'.1 ha'.2 hb'.2 hc'.2)

#print axioms cyclicTriangle

end Kauffman.Flat
