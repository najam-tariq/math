import Witness.DyadicCycleBands

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

variable {X : Type*} {F S V : X → X} {I : Set X}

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

theorem DyadicBranchData.cantor_mapS (D : DyadicBranchData F S V I) :
    MapsTo S (dyadicCantor F S I) (dyadicCantor F S I) := by
  intro x hx
  apply mem_iInter.mpr
  intro n
  apply D.level_nested (Nat.le_succ n)
  rw [D.level_succ n]
  exact Or.inl (mem_image_of_mem _ (mem_iInter.mp hx n))

theorem DyadicBranchData.cantor_mapV (D : DyadicBranchData F S V I) :
    MapsTo V (dyadicCantor F S I) (dyadicCantor F S I) := by
  intro x hx
  apply mem_iInter.mpr
  intro n
  apply D.level_nested (Nat.le_succ n)
  rw [D.level_succ n]
  exact Or.inr (mem_image_of_mem _ (mem_iInter.mp hx n))

/-- The nested limit splits into its two first-level copies,
with no appeal to an assumed symbolic parametrization. -/
theorem DyadicBranchData.cantor_split (D : DyadicBranchData F S V I) :
    dyadicCantor F S I=S '' dyadicCantor F S I ∪ V '' dyadicCantor F S I := by
  apply subset_antisymm _ (union_subset D.cantor_mapS.image_subset D.cantor_mapV.image_subset)
  intro x hx
  have h₁ := mem_iInter.mp hx 1
  change x∈dyadicBands F S I (0+1) at h₁
  rw [D.level_succ 0] at h₁
  rcases h₁ with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
  · apply Or.inl
    apply mem_image_of_mem
    apply mem_iInter.mpr
    intro n
    have hh := mem_iInter.mp hx (n+1)
    rw [D.level_succ n] at hh
    rcases hh with ⟨z,hz,he⟩|⟨z,hz,he⟩
    · exact (D.scale_inj (D.level_subset n hz) (D.level_subset 0 hy) he) ▸ hz
    · exact False.elim ((Set.disjoint_left.mp D.separate)
        (mem_image_of_mem _ (D.level_subset 0 hy)) ⟨z,D.level_subset n hz,he⟩)
  · apply Or.inr
    apply mem_image_of_mem
    apply mem_iInter.mpr
    intro n
    have hh := mem_iInter.mp hx (n+1)
    rw [D.level_succ n] at hh
    rcases hh with ⟨z,hz,he⟩|⟨z,hz,he⟩
    · exact False.elim ((Set.disjoint_left.mp D.separate)
        ⟨z,D.level_subset n hz,he⟩ (mem_image_of_mem _ (D.level_subset 0 hy)))
    · exact (D.inverse_inj (D.level_subset n hz) (D.level_subset 0 hy) he) ▸ hz

theorem DyadicBranchData.iterate_mem_band (D : DyadicBranchData F S V I)
    {n i : ℕ} (hi : i<2^n) {x : X} (hx : x∈dyadicBand F S I n i) (m : ℕ) :
    (F^[m]) x∈dyadicBand F S I n ((i+m)%2^n) := by
  induction m with
  | zero => simpa only [add_zero,Nat.mod_eq_of_lt hi,iterate_zero,id_eq] using hx
  | succ m ih =>
    have hN : 0<(2:ℕ)^n := by positivity
    have h : F ((F^[m]) x) ∈ F '' dyadicBand F S I n ((i+m)%2^n) := mem_image_of_mem _ ih
    rw [D.cycle_image n _ (Nat.mod_lt _ hN),Nat.mod_add_mod] at h
    simpa [iterate_succ_apply',Nat.add_assoc] using h

private theorem dyadic_reaches_phase {N i j : ℕ} (hi : i<N) (hj : j<N) :
    ∃ m : ℕ, (i+m)%N=j := by
  refine ⟨j+N-i,?_⟩
  rw [show i+(j+N-i)=j+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]

section Metric

variable [MetricSpace X]

theorem DyadicBranchData.band_distance (D : DyadicBranchData F S V I)
    {κ M : ℝ} (hκ : 0≤κ) (hI : ∀ x∈I, ∀ y∈I, dist x y ≤ M)
    (hS : ∀ x∈I, ∀ y∈I, dist (S x) (S y) ≤ κ*dist x y)
    (hV : ∀ x∈I, ∀ y∈I, dist (V x) (V y) ≤ κ*dist x y) (n : ℕ) :
    ∀ j<2^n, ∀ x∈dyadicBand F S I n j, ∀ y∈dyadicBand F S I n j, dist x y ≤ κ^n*M := by
  induction n with
  | zero =>
    intro j _ x hx y hy
    simpa using hI x (D.band_subset 0 j hx) y (D.band_subset 0 j hy)
  | succ n ih =>
    intro j hj x hx y hy
    have hj₂ : j/2<2^n := by rw [pow_succ] at hj; omega
    by_cases hp : j%2=0
    · rw [show j=2*(j/2) by omega,D.band_even] at hx hy
      obtain ⟨u,hu,rfl⟩ := hx
      obtain ⟨v,hv,rfl⟩ := hy
      calc
        dist (S u) (S v) ≤ κ*dist u v := hS _ (D.band_subset n _ hu) _ (D.band_subset n _ hv)
        _ ≤ κ*(κ^n*M) := mul_le_mul_of_nonneg_left (ih _ hj₂ _ hu _ hv) hκ
        _ = _ := by rw [pow_succ]; ring
    · rw [show j=2*(j/2)+1 by omega,D.band_odd n _ hj₂] at hx hy
      obtain ⟨u,hu,rfl⟩ := hx
      obtain ⟨v,hv,rfl⟩ := hy
      calc
        dist (V u) (V v) ≤ κ*dist u v := hV _ (D.band_subset n _ hu) _ (D.band_subset n _ hv)
        _ ≤ κ*(κ^n*M) := mul_le_mul_of_nonneg_left
          (ih _ (Nat.mod_lt _ (by positivity)) _ hu _ hv) hκ
        _ = _ := by rw [pow_succ]; ring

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

omit [MetricSpace X] in
private theorem dyadic_phase_unique (D : DyadicBranchData F S V I)
    {n i j : ℕ} (hi : i<2^n) (hj : j<2^n) {x : X}
    (hx : x∈dyadicBand F S I n i) (hy : x∈dyadicBand F S I n j) : i=j := by
  by_contra h
  exact (Set.disjoint_left.mp (D.bands_disjoint n i j hi hj h)) hx hy

/-- The finite cycles and shrinking band distances give an
invertible limit dynamics with both half-orbits dense. -/
theorem DyadicBranchData.cantor_dense_half_orbits (D : DyadicBranchData F S V I)
    (hComp : IsCompact I) (hFc : Continuous F) (hSc : Continuous S)
    {κ M : ℝ} (hκ : 0≤κ) (hκ₁ : κ<1) (hI : ∀ x∈I, ∀ y∈I, dist x y ≤ M)
    (hS : ∀ x∈I, ∀ y∈I, dist (S x) (S y) ≤ κ*dist x y)
    (hV : ∀ x∈I, ∀ y∈I, dist (V x) (V y) ≤ κ*dist x y) :
    ∃ T : dyadicCantor F S I ≃ dyadicCantor F S I,
      (∀ x, (T x:X)=F x) ∧
      (∀ x, DenseRange (fun n : ℕ => ((⇑T)^[n]) x)) ∧
      ∀ x, DenseRange (fun n : ℕ => ((⇑T.symm)^[n]) x) := by
  let K := dyadicCantor F S I
  have hlim : Tendsto (fun n : ℕ => κ^n*M) atTop (𝓝 (0:ℝ)) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ hκ₁).mul_const M
  have hDist := D.band_distance hκ hI hS hV
  have hInj : InjOn F K := by
    intro x hx y hy hxy
    have hb (n : ℕ) : dist x y≤κ^n*M := by
      have hN : 0<(2:ℕ)^n := by positivity
      obtain ⟨i,hi,hiX⟩ := mem_dyadicBands.mp (mem_iInter.mp hx n)
      obtain ⟨j,hj,hjY⟩ := mem_dyadicBands.mp (mem_iInter.mp hy n)
      have hFi : F x ∈ dyadicBand F S I n ((i+1)%2^n) := by
        rw [←D.cycle_image n i hi]; exact mem_image_of_mem _ hiX
      have hFj : F x ∈ dyadicBand F S I n ((j+1)%2^n) := by
        rw [hxy,←D.cycle_image n j hj]; exact mem_image_of_mem _ hjY
      have hEq := dyadic_succ_mod_injective hi hj
        (dyadic_phase_unique D (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) hFi hFj)
      exact hDist n i hi x hiX y (hEq.symm ▸ hjY)
    exact dist_le_zero.mp (ge_of_tendsto' hlim hb)
  let f : K → K := fun x => ⟨F x,D.cantor_mapF x.property⟩
  have hfI : Injective f :=
    fun x y h => Subtype.ext (hInj x.property y.property (congrArg Subtype.val h))
  have hfS : Surjective f := by
    intro y
    obtain ⟨x,hx,hxy⟩ := D.cantor_surj hComp hFc hSc y.property
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  let T := Equiv.ofBijective f ⟨hfI,hfS⟩
  have hT (x : K) : (T x:X)=F x := rfl
  have hIter (x : K) (m : ℕ) : (((⇑T)^[m]) x:X)=(F^[m]) x := by
    induction m with
    | zero => rfl
    | succ m hm => rw [iterate_succ_apply',iterate_succ_apply',hT,hm]
  refine ⟨T,hT,?_,?_⟩
  · intro x
    apply Metric.denseRange_iff.mpr
    intro y ε hε
    obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    obtain ⟨i,hi,hx⟩ := mem_dyadicBands.mp (mem_iInter.mp x.property n)
    obtain ⟨j,hj,hy⟩ := mem_dyadicBands.mp (mem_iInter.mp y.property n)
    obtain ⟨m,hm⟩ := dyadic_reaches_phase hi hj
    refine ⟨m,?_⟩
    have hXm : (F^[m]) x∈dyadicBand F S I n j := by
      have h := D.iterate_mem_band hi hx m
      rwa [hm] at h
    change dist (y:X) ((((⇑T)^[m]) x):X) < ε
    rw [hIter]
    exact (hDist n j hj y hy _ hXm).trans_lt hn
  · intro x
    apply Metric.denseRange_iff.mpr
    intro y ε hε
    obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    have hN : 0<(2:ℕ)^n := by positivity
    obtain ⟨i,hi,hx⟩ := mem_dyadicBands.mp (mem_iInter.mp x.property n)
    obtain ⟨j,hj,hy⟩ := mem_dyadicBands.mp (mem_iInter.mp y.property n)
    obtain ⟨m,hm⟩ := dyadic_reaches_phase hj hi
    let z := ((⇑T.symm)^[m]) x
    obtain ⟨k,hk,hz⟩ := mem_dyadicBands.mp (mem_iInter.mp z.property n)
    have hFz : (F^[m]) z=(x:X) := by
      rw [←hIter]
      exact congrArg Subtype.val ((show LeftInverse (⇑T) (⇑T.symm) from T.apply_symm_apply).iterate m x)
    have hh := D.iterate_mem_band hk hz m
    rw [hFz] at hh
    have hq := dyadic_phase_unique D (Nat.mod_lt _ hN) hi hh hx
    have hMod : k+m ≡ j+m [MOD 2^n] := hq.trans hm.symm
    have hkj := (Nat.ModEq.add_right_cancel' m hMod).eq_of_lt_of_lt hk hj
    refine ⟨m,?_⟩
    change dist (y:X) (z:X)<ε
    exact (hDist n j hj _ hy _ (hkj ▸ hz)).trans_lt hn

end Metric

#print axioms DyadicBranchData.cantor_split
#print axioms DyadicBranchData.band_distance
#print axioms DyadicBranchData.cantor_surj
#print axioms DyadicBranchData.cantor_dense_half_orbits

end
end FeigenbaumTangency
