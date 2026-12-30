import NT.Analysis.CrackSupport.ArcSeamPartition

open Set

namespace MumfordShah
noncomputable section

theorem ArcSeamPartition.n_pos {γ : Arc} {j : ℕ} (D : ArcSeamPartition γ j) : 0<D.n := by
  by_contra! h
  have he : Fin.last D.n=(0 : Fin (D.n+1)) := by
    apply Fin.ext
    change D.n=0
    omega
  have hh := D.last
  rw [he,D.first] at hh
  exact zero_ne_one hh

/-- The closed parameter edges cover the whole original closed interval,
including an original endpoint that lies in the interior of the square. -/
theorem ArcSeamPartition.exists_edge_cover {γ : Arc} {j : ℕ} (D : ArcSeamPartition γ j)
    {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    ∃ k : Fin D.n, x∈Icc (D.t k.castSucc) (D.t k.succ) := by
  classical
  by_cases h : x<1
  · let S : Finset (Fin (D.n+1)) := Finset.univ.filter fun k => x<D.t k
    have hS : S.Nonempty := ⟨Fin.last _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.last ▸ h⟩⟩
    let i := S.min' hS
    have hi : x<D.t i := (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hi₀ : i≠0 := by
      intro he
      rw [he,D.first] at hi
      exact (not_lt_of_ge hx.1) hi
    let k := i.pred hi₀
    have hk : k.succ=i := Fin.succ_pred _ _
    refine ⟨k,?_,hk ▸ hi.le⟩
    by_contra! hlt
    have hm : k.castSucc∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩
    have hf : i ≤ k.castSucc := S.min'_le _ hm
    have hLt : k.castSucc < i := hk ▸ Fin.castSucc_lt_succ
    exact (not_lt_of_ge hf) hLt
  · have hex : x=1 := le_antisymm hx.2 (le_of_not_gt h)
    let i := Fin.last D.n
    have hi₀ : i≠0 := by
      intro he
      have h' := congrArg Fin.val he
      change D.n=0 at h'
      exact D.n_pos.ne' h'
    let k := i.pred hi₀
    have hk : k.succ=i := Fin.succ_pred _ _
    refine ⟨k,?_,?_⟩
    · rw [hex]
      exact (D.paths _).2
    · rw [hex,hk]
      exact D.last.ge

theorem ArcSeamPartition.edge_disjoint {γ : Arc} {j : ℕ} (D : ArcSeamPartition γ j)
    {i k : Fin D.n} (hne : i≠k) :
    Disjoint (Ioo (D.t i.castSucc) (D.t i.succ)) (Icc (D.t k.castSucc) (D.t k.succ)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne hne with h|h
  · have h' : i.succ ≤ k.castSucc := by
      simp only [Fin.lt_def,Fin.le_def,Fin.val_succ,Fin.val_castSucc] at h ⊢
      omega
    exact (not_lt_of_ge (hy.1.trans' (D.strict.monotone h'))) hx.2
  · have h' : k.succ ≤ i.castSucc := by
      simp only [Fin.lt_def,Fin.le_def,Fin.val_succ,Fin.val_castSucc] at h ⊢
      omega
    exact (not_lt_of_ge (hy.2.trans (D.strict.monotone h'))) hx.1

def ArcSeamPartition.edgeArc {γ : Arc} {j : ℕ} (D : ArcSeamPartition γ j) (i : Fin D.n) : Arc :=
  γ.subarc (D.paths i.castSucc).1 (D.strict Fin.castSucc_lt_succ) (D.paths i.succ).2

theorem ArcSeamPartition.edgeArc_closed {γ : Arc} {j : ℕ} (D : ArcSeamPartition γ j) (i : Fin D.n) :
    (D.edgeArc i).map '' Icc (0:ℝ) 1=γ.map '' Icc (D.t i.castSucc) (D.t i.succ) :=
  γ.subarc_image_Icc _ _ _

theorem ArcSeamPartition.edgeArc_open {γ : Arc} {j : ℕ} (D : ArcSeamPartition γ j) (i : Fin D.n) :
    (D.edgeArc i).map '' Ioo (0:ℝ) 1=γ.map '' Ioo (D.t i.castSucc) (D.t i.succ) :=
  γ.subarc_image_Ioo _ _ _

/-- An arc segment with no interior parameter on a seam cannot change
sides there. This includes the limiting original endpoint values. -/
theorem le_on_closed_of_no_eq_inside {a b s : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hne : ∀ x ∈ Ioo a b, f x≠s)
    {x : ℝ} (hx : x ∈ Icc a b) (hlt : f x<s) :
    ∀ y ∈ Icc a b, f y≤ s := by
  intro y hy
  by_contra! hgt
  have hU : uIcc x y ⊆ Icc a b := uIcc_subset_Icc hx hy
  have ht : s ∈ uIcc (f x) (f y) := by
    rw [uIcc_of_le (hlt.le.trans hgt.le)]
    exact ⟨hlt.le,hgt.le⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_uIcc (hf.mono hU) ht
  have htx : t≠x := fun h => (ne_of_lt hlt) (h ▸ he)
  have hty : t≠y := fun h => (ne_of_gt hgt) (h ▸ he)
  have hMin : min x y < t := lt_of_le_of_ne ht.1 (by
    rcases min_choice x y with h|h
    · rw [h]; exact htx.symm
    · rw [h]; exact hty.symm)
  have hMax : t < max x y := lt_of_le_of_ne ht.2 (by
    rcases max_choice x y with h|h
    · rw [h]; exact htx
    · rw [h]; exact hty)
  exact hne t ⟨(le_min hx.1 hy.1).trans_lt hMin,hMax.trans_le (max_le hx.2 hy.2)⟩ he

def ArcSeamPartition.exteriorEdge {γ : Arc} {j : ℕ} (D : ArcSeamPartition γ j)
    (i : Fin D.n) : Prop :=
  (∀ t ∈ Icc (D.t i.castSucc) (D.t i.succ), coordCLM 0 (γ.map t)≤testLeft j) ∨
    (∀ t ∈ Icc (D.t i.castSucc) (D.t i.succ), testRight j≤coordCLM 0 (γ.map t))

theorem ArcSeamPartition.exteriorEdge_of_point {γ : Arc} {j : ℕ} (D : ArcSeamPartition γ j)
    (i : Fin D.n) {x : ℝ} (hx : x∈Icc (D.t i.castSucc) (D.t i.succ))
    (hout : coordCLM 0 (γ.map x)<testLeft j ∨ testRight j<coordCLM 0 (γ.map x)) :
    D.exteriorEdge i := by
  let f (x : ℝ) := coordCLM 0 (γ.map x)
  have hf : ContinuousOn f (Icc (D.t i.castSucc) (D.t i.succ)) :=
    (coordCLM 0).continuous.comp_continuousOn
      (γ.continuous.mono (Icc_subset_Icc (D.paths _).1 (D.paths _).2))
  rcases hout with h|h
  · exact Or.inl (le_on_closed_of_no_eq_inside hf (fun t ht => (D.no_seam_inside i ht).1) hx h)
  · apply Or.inr
    have hne (t : ℝ) (ht : t ∈ Ioo (D.t i.castSucc) (D.t i.succ)) : -f t ≠ -testRight j :=
      fun h => (D.no_seam_inside i ht).2 (neg_injective h)
    have hh := le_on_closed_of_no_eq_inside hf.neg hne hx (neg_lt_neg h)
    intro t ht
    exact neg_le_neg_iff.mp (hh t ht)

#print axioms ArcSeamPartition.exists_edge_cover
#print axioms ArcSeamPartition.edge_disjoint
#print axioms ArcSeamPartition.exteriorEdge_of_point

end
end MumfordShah
