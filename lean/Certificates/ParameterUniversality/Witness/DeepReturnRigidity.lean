import Witness.FeigenbaumCodingSlope

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

variable {X : Type*} [MetricSpace X] {F S V : X → X} {I : Set X}

/-- Any open neighborhood of the nested limit contains every
sufficiently deep cycle of compact bands. -/
theorem DyadicBranchData.eventually_levels_in_open_near_cantor
    (D : DyadicBranchData F S V I) (hI : IsCompact I) (hF : Continuous F) (hS : Continuous S)
    {O : Set X} (hO : IsOpen O) (hK : dyadicCantor F S I ⊆ O) :
    ∀ᶠ n in atTop, dyadicBands F S I n ⊆ O := by
  have hex : ∃ n : ℕ, dyadicBands F S I n ⊆ O := by
    by_contra! hall
    let A := fun n => dyadicBands F S I n ∩ Oᶜ
    have hNon (n : ℕ) : (A n).Nonempty := by
      obtain ⟨x,hx,hxO⟩ := Set.not_subset.mp (hall n)
      exact ⟨x,hx,hxO⟩
    have hC (n : ℕ) : IsCompact (A n) :=
      (dyadic_level_compact hI hF hS n).inter_right hO.isClosed_compl
    have hNest (n : ℕ) : A (n+1) ⊆ A n :=
      inter_subset_inter_left _ (D.level_nested (Nat.le_succ n))
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A hNest
      hNon (hC 0) (fun n => (hC n).isClosed)
    exact (mem_iInter.mp hx 0).2 (hK (mem_iInter.mpr (fun n => (mem_iInter.mp hx n).1)))
  obtain ⟨n,hn⟩ := hex
  exact (eventually_ge_atTop n).mono (fun m hm => (D.level_nested hm).trans hn)

/-- Two maps agreeing on a forward invariant set have the
same entire forward orbit for every point of that set. -/
theorem eqOn_iterates_of_mapsTo {Y : Type*} {G f : Y → Y} {J : Set Y}
    (hInv : MapsTo f J J) (hEq : EqOn G f J) (m : ℕ) :
    EqOn (G^[m]) (f^[m]) J := by
  intro x hx
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    exact hEq ((hInv.iterate m) hx)

omit [MetricSpace X] in
/-- On a sufficiently deep trapping cycle, changing the map
outside the bands leaves its normalized return exactly equal
to the old fixed-point return, as a map on the whole interval. -/
theorem DyadicBranchData.deep_return_eq_of_eqOn_level
    (D : DyadicBranchData F S V I) {G : X → X} {n : ℕ}
    (hEq : EqOn G F (dyadicBands F S I n)) :
    EqOn ((G^[2^n]) ∘ (S^[n])) ((S^[n]) ∘ F) I := by
  have hMaps : MapsTo F (dyadicBands F S I n) (dyadicBands F S I n) := by
    intro x hx
    rw [←D.level_onto n]
    exact mem_image_of_mem F hx
  intro x hx
  have hBand : ((S^[n]) x)∈dyadicBands F S I n := by
    refine mem_dyadicBands.mpr ⟨0,by positivity,?_⟩
    simp only [dyadicBand,iterate_zero,image_id]
    exact mem_image_of_mem _ hx
  exact (eqOn_iterates_of_mapsTo hMaps hEq (2^n) hBand).trans
    (scaled_return_identity D.mapF D.scale D.square_scale n x hx)

/-- If a postcomposition direction vanishes on a neighborhood
of the limit, the entire affine perturbation line has the
identical deep returns on the full normalized interval. -/
theorem DyadicBranchData.postcomposition_same_deep_returns
    {F S V : ℝ → ℝ} {I : Set ℝ}
    (D : DyadicBranchData F S V I) (hI : IsCompact I) (hF : Continuous F) (hS : Continuous S)
    {k : ℝ → ℝ} {O : Set ℝ}
    (hO : IsOpen O) (hK : dyadicCantor F S I ⊆ O) (hk : EqOn k 0 O) :
    ∀ᶠ n in atTop, ∀ t : ℝ,
      EqOn (((fun x => F x+t*k (F x))^[2^n]) ∘ (S^[n])) ((S^[n]) ∘ F) I := by
  filter_upwards [D.eventually_levels_in_open_near_cantor hI hF hS hO hK] with n hn
  intro t
  apply D.deep_return_eq_of_eqOn_level
  intro x hx
  have hFx : F x∈dyadicBands F S I n := by
    rw [←D.level_onto n]
    exact mem_image_of_mem _ hx
  have he : k (F x)=0 := hk (hn hFx)
  simp [he]

/-- For the real fixed equation and the actual nested
Cantor set, the affine postcomposition perturbation has
identical deep return maps whenever its field vanishes near
that set. This is the dynamical part of the normal-locality
argument. -/
theorem TangencyRightBranch.real_cantor_postcomposition_same_deep_returns
    {F ψ W U : ℝ → ℝ} {a : ℝ}
    (R : TangencyRightBranch F ψ a) (C : SquarePushforwardChart F ψ W U (-a) 1)
    (hFa : a < F a) (hFixed : ∀ x∈Icc (-a) 1, F (F (-a*x))= -a*F x)
    {k : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O)
    (hK : realFeigenbaumCantor F a ⊆ O) (hk : EqOn k 0 O) :
    let S := fun x : ℝ => -a*x
    ∀ᶠ n in atTop, ∀ t : ℝ,
      EqOn (((fun x => F x+t*k (F x))^[2^n]) ∘ (S^[n])) ((S^[n]) ∘ F) (Icc (-a) 1) :=
  (R.dyadicBranchData_of_fixed_equation C hFa hFixed).postcomposition_same_deep_returns
    isCompact_Icc R.smoothF.continuous (continuous_const.mul continuous_id) hO hK hk

#print axioms DyadicBranchData.eventually_levels_in_open_near_cantor
#print axioms DyadicBranchData.deep_return_eq_of_eqOn_level
#print axioms DyadicBranchData.postcomposition_same_deep_returns
#print axioms TangencyRightBranch.real_cantor_postcomposition_same_deep_returns

end
end FeigenbaumTangency
