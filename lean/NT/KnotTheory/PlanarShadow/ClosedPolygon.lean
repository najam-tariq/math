import NT.KnotTheory.PlanarShadow.Polygon

namespace Kauffman.Plane.Polygon

open Set

variable {n : ℕ} (P : Polygon n)

def interval (i : Fin n) : Set ℝ := Icc (i.val:ℝ) ((i.val:ℝ)+1)

def arcMap (i : Fin n) (x : ℝ) : Point := P.drawOnEdge i (x-i.val)

theorem continuous_arcMap (i : Fin n) : Continuous (P.arcMap i) := by
  unfold arcMap drawOnEdge
  fun_prop

theorem next_of_val_succ {i j : Fin n} (h : i.val+1=j.val) : next i=j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have hi : i.val<n := by have hj := j.isLt; omega
    apply Fin.ext
    exact (congrArg Fin.val (finRotate_of_lt hi)).trans h

theorem arcs_agree (i j : Fin n) (x : ℝ) (hi : x∈interval i) (hj : x∈interval j) :
    P.arcMap i x=P.arcMap j x := by
  wlog hij : i≤j
  · exact (this P j i x hj hi (le_of_not_ge hij)).symm
  by_cases he : i=j
  · subst j
    rfl
  · have hij' : i.val<j.val := lt_of_le_of_ne hij (fun h => he (Fin.ext h))
    have hj' : j.val ≤ i.val+1 := by
      have h : (j.val:ℝ)≤(i.val:ℝ)+1 := hj.1.trans hi.2
      exact_mod_cast h
    have hval : i.val+1=j.val := by omega
    have hval' : (i.val:ℝ)+1=(j.val:ℝ) := by exact_mod_cast hval
    have hx : x=(j.val:ℝ) := le_antisymm (hi.2.trans_eq hval') hj.1
    have hz : x-(i.val:ℝ)=1 := by linarith only [hx,hval']
    have ho : x-(j.val:ℝ)=0 := by rw [hx,sub_self]
    rw [arcMap,arcMap,hz,ho,P.drawOnEdge_one,P.drawOnEdge_zero,next_of_val_succ hval]

theorem intervals_cover (hn : 0<n) : (⋃ i : Fin n, interval i)=Icc (0:ℝ) n := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    have hni : (i.val:ℝ)+1≤(n:ℝ) := by exact_mod_cast i.isLt
    exact ⟨(Nat.cast_nonneg _).trans hi.1,hi.2.trans hni⟩
  · intro hx
    rcases eq_or_lt_of_le hx.2 with he|hlt
    · let i : Fin n := ⟨n-1,by omega⟩
      have hi : i.val+1=n := by dsimp [i]; omega
      have hj : (i.val:ℝ)+1=n := by exact_mod_cast hi
      refine ⟨i,?_⟩
      change (i.val:ℝ)≤x ∧ x≤(i.val:ℝ)+1
      constructor <;> linarith only [he,hj]
    · let k := ⌊x⌋₊
      have hk : k<n := by
        have h := (Nat.floor_le hx.1).trans_lt hlt
        exact_mod_cast h
      exact ⟨⟨k,hk⟩,Nat.floor_le hx.1,(Nat.lt_floor_add_one x).le⟩

noncomputable def realization (x : ℝ) : Point := by
  classical
  exact if h : ∃ i : Fin n, x∈interval i then P.arcMap (Classical.choose h) x else 0

theorem realization_eq (i : Fin n) (x : ℝ) (hx : x∈interval i) :
    P.realization x=P.arcMap i x := by
  have h : ∃ i : Fin n, x∈interval i := ⟨i,hx⟩
  unfold realization
  rw [dif_pos h]
  exact P.arcs_agree _ _ _ (Classical.choose_spec h) hx

/-- Piecewise affine interpolation is a closed continuous loop. Its
endpoints are the same initial vertex. -/
def ClosedRealization : Prop :=
  ∃ f : ℝ → Point, ContinuousOn f (Icc (0:ℝ) n) ∧ f 0=f n ∧
    ∀ i : Fin n, ∀ x∈interval i, f x=P.arcMap i x

theorem closed_realization (hn : 0<n) : P.ClosedRealization := by
  refine ⟨P.realization,?_,?_,P.realization_eq⟩
  · rw [← intervals_cover hn]
    exact (locallyFinite_of_finite (f := fun i : Fin n => interval i)).continuousOn_iUnion
      (fun _ => isClosed_Icc) (fun i =>
        (P.continuous_arcMap i).continuousOn.congr (fun x hx => P.realization_eq i x hx))
  · cases n with
    | zero => omega
    | succ k =>
      let f : Fin (k+1) := ⟨0,Nat.zero_lt_succ _⟩
      let l : Fin (k+1) := Fin.last k
      have hf : (0:ℝ)∈interval f := by simp [interval,f]
      have hl : (↑(k+1):ℝ)∈interval l := by
        change (k:ℝ)≤((k+1:ℕ):ℝ) ∧ ((k+1:ℕ):ℝ)≤(k:ℝ)+1
        push_cast
        constructor <;> linarith
      rw [P.realization_eq f _ hf,P.realization_eq l _ hl]
      have he : next l=f := @finRotate_last k
      have hleft : P.arcMap f 0=embed (P.site f) := by simp [arcMap,f]
      have hright : P.arcMap l (k+1)=embed (P.site f) := by
        rw [arcMap,show (k:ℝ)+1-(l.val:ℝ)=1 by simp [l],P.drawOnEdge_one,he]
      rw [hleft]
      exact (by exact_mod_cast hright : P.arcMap l (((k+1:ℕ):ℝ))=embed (P.site f)).symm

#print axioms closed_realization

end Kauffman.Plane.Polygon
