import Mathlib

namespace FeigenbaumSpatial

open Set Filter Function
open scoped Topology
noncomputable section

/-- Iterating the fixed-point identity produces the exact
scaled return equation on the invariant interval. -/
theorem scaled_return_identity {α : Type*} {F S : α → α} {I : Set α}
    (hF : MapsTo F I I) (hS : MapsTo S I I)
    (hEq : ∀ x∈I, F (F (S x))=S (F x)) :
    ∀ n : ℕ, ∀ x∈I, (F^[2^n]) ((S^[n]) x)=(S^[n]) (F x) := by
  intro n
  induction n with
  | zero => intro x hx; simp
  | succ n ih =>
    intro x hx
    rw [pow_succ,show 2^n*2=2^n+2^n by omega,iterate_add_apply,
      iterate_succ_apply (f:=S),ih _ (hS hx),ih _ (hF (hS hx)),hEq x hx]
    rfl

variable {X : Type*}

def dyadicBand (F S : X → X) (I : Set X) (n j : ℕ) : Set X :=
  (F^[j]) '' ((S^[n]) '' I)

def dyadicBands (F S : X → X) (I : Set X) (n : ℕ) : Set X :=
  ⋃ j : Fin (2^n), dyadicBand F S I n j

theorem mem_dyadicBands {F S : X → X} {I : Set X} {n : ℕ} {x : X} :
    x∈dyadicBands F S I n ↔ ∃ j<2^n, x∈dyadicBand F S I n j := by
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact ⟨j,j.isLt,hj⟩
  · rintro ⟨j,hj,hx⟩
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩

/-- Data for the two branches of a real period-doubling
fixed point, used here without any Cantor orbit premise. -/
structure DyadicBranchData (F S V : X → X) (I : Set X) : Prop where
  onto : F '' I=I
  scale : MapsTo S I I
  inverse : MapsTo V I I
  square_scale : ∀ x∈I, F (F (S x))=S (F x)
  odd_scale : ∀ x∈I, F (S x)=V (F x)
  scale_inj : InjOn S I
  inverse_inj : InjOn V I
  separate : Disjoint (S '' I) (V '' I)

variable {F S V : X → X} {I : Set X}

theorem DyadicBranchData.mapF (D : DyadicBranchData F S V I) : MapsTo F I I :=
  fun _ hx => D.onto ▸ mem_image_of_mem F hx

theorem DyadicBranchData.band_subset (D : DyadicBranchData F S V I) (n j : ℕ) :
    dyadicBand F S I n j ⊆ I :=
  ((D.mapF.iterate j).mono_left ((D.scale.iterate n).image_subset)).image_subset

theorem DyadicBranchData.level_subset (D : DyadicBranchData F S V I) (n : ℕ) :
    dyadicBands F S I n ⊆ I := by
  intro x hx
  obtain ⟨j,_,h⟩ := mem_dyadicBands.mp hx
  exact D.band_subset n j h

theorem DyadicBranchData.step_scale (D : DyadicBranchData F S V I) (j : ℕ) {x : X} (hx : x∈I) :
    (F^[2*j]) (S x)=S ((F^[j]) x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)=2+2*j by omega,iterate_add_apply,ih]
    simpa only [iterate_succ_apply',iterate_one] using D.square_scale _ ((D.mapF.iterate j) hx)

theorem DyadicBranchData.band_even (D : DyadicBranchData F S V I) (n j : ℕ) :
    dyadicBand F S I (n+1) (2*j)=S '' dyadicBand F S I n j := by
  unfold dyadicBand
  rw [iterate_succ' S n]
  simp only [image_image]
  apply image_congr
  intro x hx
  change (F^[2*j]) (S ((S^[n]) x))=S ((F^[j]) ((S^[n]) x))
  exact D.step_scale j ((D.scale.iterate n) hx)

theorem DyadicBranchData.band_odd_raw (D : DyadicBranchData F S V I) (n j : ℕ) :
    dyadicBand F S I (n+1) (2*j+1)=V '' dyadicBand F S I n (j+1) := by
  unfold dyadicBand
  rw [iterate_succ' S n]
  simp only [image_image]
  apply image_congr
  intro x hx
  change (F^[2*j+1]) (S ((S^[n]) x)) = V ((F^[j+1]) ((S^[n]) x))
  rw [iterate_succ_apply' F (2*j),D.step_scale j ((D.scale.iterate n) hx),
    iterate_succ_apply' F j]
  exact D.odd_scale _ ((D.mapF.iterate j) ((D.scale.iterate n) hx))

theorem DyadicBranchData.band_wrap (D : DyadicBranchData F S V I) (n : ℕ) :
    dyadicBand F S I n (2^n)=dyadicBand F S I n 0 := by
  calc
    dyadicBand F S I n (2^n) = (S^[n]) '' (F '' I) := by
      simp only [dyadicBand,image_image]
      apply image_congr
      intro x hx
      exact scaled_return_identity D.mapF D.scale D.square_scale n x hx
    _ = dyadicBand F S I n 0 := by rw [D.onto]; simp [dyadicBand]

theorem DyadicBranchData.band_succ_mod (D : DyadicBranchData F S V I) (n j : ℕ) (hj : j<2^n) :
    dyadicBand F S I n (j+1)=dyadicBand F S I n ((j+1)%2^n) := by
  by_cases h : j+1<2^n
  · rw [Nat.mod_eq_of_lt h]
  · have he : j+1=2^n := by omega
    rw [he,Nat.mod_self,D.band_wrap]

theorem DyadicBranchData.band_odd (D : DyadicBranchData F S V I) (n j : ℕ) (hj : j<2^n) :
    dyadicBand F S I (n+1) (2*j+1)=V '' dyadicBand F S I n ((j+1)%2^n) := by
  rw [D.band_odd_raw,D.band_succ_mod n j hj]

theorem dyadic_succ_mod_injective {N i j : ℕ} (hi : i<N) (hj : j<N)
    (h : (i+1)%N=(j+1)%N) : i=j := by
  by_cases hi' : i+1 < N
  · rw [Nat.mod_eq_of_lt hi'] at h
    by_cases hj' : j+1 < N
    · rw [Nat.mod_eq_of_lt hj'] at h
      omega
    · have he : j+1=N := by omega
      rw [he,Nat.mod_self] at h
      omega
  · have he : i+1=N := by omega
    rw [he,Nat.mod_self] at h
    by_cases hj' : j+1 < N
    · rw [Nat.mod_eq_of_lt hj'] at h
      omega
    · omega

private theorem dyadic_exists_predecessor {N : ℕ} (hN : 0<N) {j : ℕ} (hj : j<N) :
    ∃ k<N, (k+1)%N=j := by
  by_cases h : j=0
  · refine ⟨N-1,by omega,?_⟩
    rw [show N-1+1=N by omega,Nat.mod_self,h]
  · refine ⟨j-1,by omega,?_⟩
    rw [show j-1+1=j by omega,Nat.mod_eq_of_lt hj]

/-- The time-ordered cyclic bands are pairwise disjoint at
each level. The odd labels are just a cyclic permutation
of the upper-branch copies of the previous level. -/
theorem DyadicBranchData.bands_disjoint (D : DyadicBranchData F S V I) (n : ℕ) :
    ∀ i j, i<2^n → j<2^n → i≠j → Disjoint (dyadicBand F S I n i) (dyadicBand F S I n j) := by
  induction n with
  | zero =>
    intro i j hi hj h
    norm_num at hi hj
    exact False.elim (h (by omega))
  | succ n ih =>
    intro i j hi hj hNe
    have hi₂ : i/2<2^n := by rw [pow_succ] at hi; omega
    have hj₂ : j/2<2^n := by rw [pow_succ] at hj; omega
    have hiE : i%2=0 → i=2*(i/2) := by omega
    have hjE : j%2=0 → j=2*(j/2) := by omega
    have hiO : i%2≠0 → i=2*(i/2)+1 := by omega
    have hjO : j%2≠0 → j=2*(j/2)+1 := by omega
    have hN : 0<(2:ℕ)^n := by positivity
    by_cases hi' : i%2=0 <;> by_cases hj' : j%2=0
    · rw [hiE hi',hjE hj',D.band_even,D.band_even]
      exact (ih _ _ hi₂ hj₂ (by omega)).image D.scale_inj (D.band_subset n _) (D.band_subset n _)
    · rw [hiE hi',hjO hj',D.band_even,D.band_odd n _ hj₂]
      exact D.separate.mono (image_mono (D.band_subset n _)) (image_mono (D.band_subset n _))
    · rw [hiO hi',hjE hj',D.band_odd n _ hi₂,D.band_even]
      exact D.separate.symm.mono (image_mono (D.band_subset n _)) (image_mono (D.band_subset n _))
    · rw [hiO hi',hjO hj',D.band_odd n _ hi₂,D.band_odd n _ hj₂]
      exact (ih _ _ (Nat.mod_lt _ hN) (Nat.mod_lt _ hN)
        (fun h => hNe (by have he := dyadic_succ_mod_injective hi₂ hj₂ h; omega))).image
          D.inverse_inj (D.band_subset n _) (D.band_subset n _)

theorem DyadicBranchData.level_succ (D : DyadicBranchData F S V I) (n : ℕ) :
    dyadicBands F S I (n+1)=S '' dyadicBands F S I n ∪ V '' dyadicBands F S I n := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,hx⟩ := mem_dyadicBands.mp hx
    have hj₂ : j/2<2^n := by rw [pow_succ] at hj; omega
    by_cases hjE : j%2=0
    · rw [show j=2*(j/2) by omega,D.band_even] at hx
      obtain ⟨y,hy,rfl⟩ := hx
      exact Or.inl (mem_image_of_mem _ (mem_dyadicBands.mpr ⟨_,hj₂,hy⟩))
    · rw [show j=2*(j/2)+1 by omega,D.band_odd n _ hj₂] at hx
      obtain ⟨y,hy,rfl⟩ := hx
      exact Or.inr (mem_image_of_mem _ (mem_dyadicBands.mpr ⟨_,Nat.mod_lt _ (by positivity),hy⟩))
  · rintro (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
    · obtain ⟨j,hj,h⟩ := mem_dyadicBands.mp hy
      refine mem_dyadicBands.mpr ⟨2*j,by rw [pow_succ]; omega,?_⟩
      rw [D.band_even]
      exact mem_image_of_mem _ h
    · obtain ⟨j,hj,h⟩ := mem_dyadicBands.mp hy
      obtain ⟨k,hk,he⟩ := dyadic_exists_predecessor (by positivity) hj
      refine mem_dyadicBands.mpr ⟨2*k+1,by rw [pow_succ]; omega,?_⟩
      rw [D.band_odd n k hk,he]
      exact mem_image_of_mem _ h

theorem DyadicBranchData.cycle_image (D : DyadicBranchData F S V I) (n j : ℕ) (hj : j<2^n) :
    F '' dyadicBand F S I n j=dyadicBand F S I n ((j+1)%2^n) := by
  rw [←D.band_succ_mod n j hj,dyadicBand,dyadicBand,iterate_succ',image_image]
  rfl

theorem DyadicBranchData.level_onto (D : DyadicBranchData F S V I) (n : ℕ) :
    F '' dyadicBands F S I n=dyadicBands F S I n := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨j,hj,h⟩ := mem_dyadicBands.mp hy
    have hh : F y ∈ F '' dyadicBand F S I n j := mem_image_of_mem _ h
    rw [D.cycle_image n j hj] at hh
    exact mem_dyadicBands.mpr ⟨_,Nat.mod_lt _ (by positivity),hh⟩
  · intro hx
    obtain ⟨j,hj,h⟩ := mem_dyadicBands.mp hx
    obtain ⟨k,hk,he⟩ := dyadic_exists_predecessor (by positivity) hj
    rw [←he,←D.cycle_image n k hk] at h
    obtain ⟨y,hy,rfl⟩ := h
    exact mem_image_of_mem _ (mem_dyadicBands.mpr ⟨k,hk,hy⟩)

theorem DyadicBranchData.level_nested (D : DyadicBranchData F S V I) :
    Antitone (dyadicBands F S I) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero =>
    have h0 : I ⊆ dyadicBands F S I 0 := by
      intro x hx
      exact mem_dyadicBands.mpr ⟨0,by norm_num,by simpa [dyadicBand] using hx⟩
    exact (D.level_subset 1).trans h0
  | succ n ih =>
    calc
      dyadicBands F S I (n+1+1) =
          S '' dyadicBands F S I (n+1) ∪ V '' dyadicBands F S I (n+1) := D.level_succ _
      _ ⊆ S '' dyadicBands F S I n ∪ V '' dyadicBands F S I n :=
        union_subset_union (image_mono ih) (image_mono ih)
      _ = dyadicBands F S I (n+1) := (D.level_succ n).symm

def dyadicCantor (F S : X → X) (I : Set X) : Set X :=
  ⋂ n, dyadicBands F S I n

theorem DyadicBranchData.cantor_subset (D : DyadicBranchData F S V I) :
    dyadicCantor F S I ⊆ I :=
  fun _ hx => D.level_subset 0 (mem_iInter.mp hx 0)

theorem DyadicBranchData.cantor_mapF (D : DyadicBranchData F S V I) :
    MapsTo F (dyadicCantor F S I) (dyadicCantor F S I) := by
  intro x hx
  apply mem_iInter.mpr
  intro n
  rw [←D.level_onto n]
  exact mem_image_of_mem _ (mem_iInter.mp hx n)

variable [MetricSpace X]

theorem dyadic_level_compact
    (hI : IsCompact I) (hF : Continuous F) (hS : Continuous S) (n : ℕ) :
    IsCompact (dyadicBands F S I n) :=
  isCompact_iUnion fun j => (hI.image (hS.iterate n)).image (hF.iterate j)

theorem dyadic_cantor_closed
    (hI : IsCompact I) (hF : Continuous F) (hS : Continuous S) :
    IsClosed (dyadicCantor F S I) :=
  isClosed_iInter fun n => (dyadic_level_compact hI hF hS n).isClosed

/-- Each point has a predecessor in the nested compact
limit, by intersecting its nonempty finite-level fibers. -/
theorem DyadicBranchData.cantor_surj (D : DyadicBranchData F S V I)
    (hI : IsCompact I) (hF : Continuous F) (hS : Continuous S) :
    SurjOn F (dyadicCantor F S I) (dyadicCantor F S I) := by
  intro y hy
  let A := fun n => dyadicBands F S I n ∩ F ⁻¹' ({y}:Set X)
  have hn (n : ℕ) : (A n).Nonempty := by
    have hh := mem_iInter.mp hy n
    rw [←D.level_onto] at hh
    obtain ⟨x,hx,hxy⟩ := hh
    exact ⟨x,hx,hxy⟩
  have hc (n : ℕ) : IsCompact (A n) :=
    (dyadic_level_compact hI hF hS n).inter_right (isClosed_singleton.preimage hF)
  have hd (n : ℕ) : A (n+1) ⊆ A n :=
    inter_subset_inter_left _ (D.level_nested (Nat.le_succ n))
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A hd hn
    (hc 0) (fun n => (hc n).isClosed)
  exact ⟨x,mem_iInter.mpr (fun n => (mem_iInter.mp hx n).1),(mem_iInter.mp hx 0).2⟩

#print axioms DyadicBranchData.cantor_surj
#print axioms DyadicBranchData.bands_disjoint
#print axioms DyadicBranchData.level_succ
#print axioms DyadicBranchData.level_onto
#print axioms DyadicBranchData.level_nested

end
end FeigenbaumSpatial
