import NT.MathematicalPhysics.Aklt.CoarseRegion

open Finset Filter
open scoped BigOperators Topology

namespace AKLT.CoarseRegion

open Site

variable {d r : ℕ}

def cubeEmbedding (d N : ℕ) : (Axis d → Fin N) ↪ Base d where
  toFun x i := (x i).val
  inj' := by
    intro x y h
    funext i
    apply Fin.ext
    have hi : ((x i).val:ℤ)=((y i).val:ℤ) := congrFun h i
    exact_mod_cast hi

/-- The literal side-N coordinate box on the coarse lattice. -/
noncomputable def cube (d N : ℕ) : Finset (Base d) := univ.map (cubeEmbedding d N)

theorem cube_card (d N : ℕ) : (cube d N).card = N^(d+1) := by
  simp [cube]

theorem mem_cube (N : ℕ) (x : Base d) :
    x ∈ cube d N ↔ ∀ i, 0 ≤ x i ∧ x i < (N:ℤ) := by
  classical
  rw [cube,Finset.mem_map]
  constructor
  · rintro ⟨u,_,rfl⟩ i
    change 0 ≤ ((u i).val:ℤ) ∧ ((u i).val:ℤ)<N
    exact ⟨Int.natCast_nonneg _,by exact_mod_cast (u i).isLt⟩
  · intro h
    let u (i : Axis d) : Fin N :=
      ⟨(x i).toNat,by
        have he : ((x i).toNat:ℤ) = x i := Int.toNat_of_nonneg (h i).1
        have hp : ((x i).toNat:ℤ)<N := he ▸ (h i).2
        exact_mod_cast hp⟩
    refine ⟨u,mem_univ _,?_⟩
    funext i
    exact Int.toNat_of_nonneg (h i).1

theorem unit_apply (i j : Axis d) : unit i j = if j=i then 1 else 0 := by
  simp [unit,Pi.single_apply]

theorem coarseNeighbor_apply (x : Base d) (p : Bool × Axis d) (j : Axis d) :
    coarseNeighbor x p j =
      if p.1 then x j-(if j=p.2 then 1 else 0) else x j+(if j=p.2 then 1 else 0) := by
  rcases p with ⟨b,i⟩
  cases b <;> simp [coarseNeighbor,Pi.add_apply,Pi.sub_apply,unit_apply]

/-- In a coordinate box, missing coarse neighbors are exactly the
ordinary lower or upper coordinate faces. -/
theorem cube_missing_neighbor_iff (N : ℕ) (x : Base d) (hx : x∈cube d N) :
    (∃ p, coarseNeighbor x p∉cube d N) ↔
      (∃ i, x i=0 ∨ x i=(N:ℤ)-1) := by
  have hh := (mem_cube N x).mp hx
  constructor
  · rintro ⟨⟨s,i⟩,h⟩
    by_contra hn
    have hn' (j : Axis d) : x j≠0 ∧ x j≠(N:ℤ)-1 := not_or.mp (fun h => hn ⟨j,h⟩)
    refine h ((mem_cube N _).mpr (fun j => ?_))
    by_cases hij : j=i
    · subst j
      have hA := hh i
      have hB := hn' i
      rw [coarseNeighbor_apply]
      cases s <;> simp <;> omega
    · rw [coarseNeighbor_apply]
      cases s <;> simpa [hij] using hh j
  · rintro ⟨i,hi|hi⟩
    · refine ⟨(true,i),?_⟩
      intro h
      have hj := ((mem_cube N _).mp h i).1
      rw [coarseNeighbor_apply] at hj
      simp [hi] at hj
    · refine ⟨(false,i),?_⟩
      intro h
      have hj := ((mem_cube N _).mp h i).2
      rw [coarseNeighbor_apply] at hj
      simp [hi] at hj

noncomputable def hubBoundary (U : Finset (Base d)) : Finset (Base d) := by
  classical
  exact U.filter (fun x => ∃ p, coarseNeighbor x p∉U)

theorem mem_hubBoundary (U : Finset (Base d)) (x : Base d) :
    x∈hubBoundary U ↔ x∈U ∧ ∃ p, coarseNeighbor x p∉U := by
  classical
  simp [hubBoundary]

noncomputable def face (d N : ℕ) (i : Axis d) (c : ℤ) : Finset (Base d) :=
  (cube d N).filter (fun x => x i=c)

theorem face_card_le (N : ℕ) (i : Axis d) (c : ℤ) :
    (face d N i c).card ≤ N^d := by
  classical
  let A := {j : Axis d // j≠i}
  let f (x : ↥(face d N i c)) (j : A) : Fin N :=
    ⟨(x.val j.val).toNat,by
      have hx := (mem_cube N x.val).mp (mem_filter.mp x.property).1 j.val
      have hbound : ((x.val j.val).toNat:ℤ)<N := Int.toNat_of_nonneg hx.1 ▸ hx.2
      exact_mod_cast hbound⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext j
    by_cases hj : j=i
    · subst j
      exact ((mem_filter.mp x.property).2).trans ((mem_filter.mp y.property).2).symm
    · have he := congrArg Fin.val (congrFun h ⟨j,hj⟩)
      change (x.val j).toNat = (y.val j).toNat at he
      have hx := (mem_cube N x.val).mp (mem_filter.mp x.property).1 j
      have hy := (mem_cube N y.val).mp (mem_filter.mp y.property).1 j
      exact (Int.toNat_of_nonneg hx.1).symm.trans
        ((congrArg (fun n : ℕ => (n:ℤ)) he).trans (Int.toNat_of_nonneg hy.1))
  have hA : Fintype.card A=d := by
    dsimp [A]
    simp
  have hF := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,hA] at hF
  exact hF

theorem cube_boundary_card_le (d N : ℕ) :
    (hubBoundary (cube d N)).card ≤ 2*(d+1)*N^d := by
  classical
  let faces (i : Axis d) := face d N i 0 ∪ face d N i ((N:ℤ)-1)
  have hs : hubBoundary (cube d N) ⊆ univ.biUnion faces := by
    intro x hx
    obtain ⟨hc,he⟩ := (mem_hubBoundary _ _).mp hx
    obtain ⟨i,hi|hi⟩ := (cube_missing_neighbor_iff N x hc).mp he
    · exact mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _
        (mem_filter.mpr ⟨hc,hi⟩)⟩
    · exact mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _
        (mem_filter.mpr ⟨hc,hi⟩)⟩
  calc
    _ ≤ (univ.biUnion faces).card := card_le_card hs
    _ ≤ ∑ i, (faces i).card := card_biUnion_le
    _ ≤ ∑ _ : Axis d, (N^d+N^d) := by
      apply sum_le_sum
      intro i _
      exact (card_union_le _ _).trans (Nat.add_le_add (face_card_le N i 0)
        (face_card_le N i ((N:ℤ)-1)))
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]; ring

def hubEmbedding (d r : ℕ) : Base d ↪ Site d r :=
  ⟨hub,fun _ _ h => Site.hub.inj h⟩

noncomputable def boundarySites (U : Finset (Base d)) (r : ℕ) : Finset (Site d r) :=
  (hubBoundary U).map (hubEmbedding d r)

theorem boundarySites_spec (U : Finset (Base d)) (v : Region U r) :
    v.val ∈ boundarySites U r ↔ BoundaryHub U v := by
  constructor
  · intro hv
    obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hv
    exact ⟨x,he.symm,((mem_hubBoundary U x).mp hx).2⟩
  · rintro ⟨x,hx,hp⟩
    have hmem := (hub_mem_region U x).mp (hx ▸ v.property)
    exact Finset.mem_map.mpr ⟨x,(mem_hubBoundary U x).mpr ⟨hmem,hp⟩,hx.symm⟩

theorem coarse_card_lower (U : Finset (Base d)) (r : ℕ) :
    U.card ≤ (region (r:=r) U).card := by
  rw [← Finset.card_map (hubEmbedding d r)]
  apply card_le_card
  intro v hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
  exact (hub_mem_region U x).mpr hx

/-- The ordinary coordinate boxes have asymptotically negligible
boundary among the physical sites of the decorated region. -/
theorem cube_boundary_proportion (d r : ℕ) :
    Tendsto (fun N : ℕ => ((boundarySites (cube d N) r).card : ℝ) /
      ((region (r:=r) (cube d N)).card : ℝ)) atTop (𝓝 0) := by
  let f (N : ℕ) : ℝ := ((boundarySites (cube d N) r).card:ℝ) /
    ((region (r:=r) (cube d N)).card:ℝ)
  change Tendsto f atTop (𝓝 0)
  apply squeeze_zero' (.of_forall (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ?_
    ((tendsto_const_nhds (x:=(2*(d+1):ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with N hn
  have hcard : (N:ℝ)^(d+1) ≤ ((region (r:=r) (cube d N)).card : ℝ) := by
    exact_mod_cast (cube_card d N).symm.trans_le (coarse_card_lower (cube d N) r)
  have hbd : ((boundarySites (cube d N) r).card:ℝ) ≤ 2*((d:ℝ)+1)*(N:ℝ)^d := by
    unfold boundarySites
    rw [card_map]
    exact_mod_cast cube_boundary_card_le d N
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  change f N ≤ 2*((d:ℝ)+1)/(N:ℝ)
  unfold f
  calc
    _ ≤ (2*((d:ℝ)+1)*(N:ℝ)^d)/(N:ℝ)^(d+1) :=
      (div_le_div_of_nonneg_right hbd (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hN _) hcard)
    _ = _ := by
      rw [pow_succ]
      field_simp

/-- A crossing physical bond is recorded once, from its inside
endpoint to its outside endpoint. -/
abbrev Crossing (U : Finset (Base d)) (r : ℕ) :=
  {p : Site d r × Site d r // p.1∈region U ∧ p.2∉region U ∧ (lattice d r).Adj p.1 p.2}

theorem crossing_starts_at_boundary (U : Finset (Base d)) (r : ℕ) (e : Crossing U r) :
    e.val.1∈boundarySites U r := by
  let v : Region U r := ⟨e.val.1,e.property.1⟩
  have hv : BoundaryHub U v := by
    by_contra hn
    exact e.property.2.1 (not_boundary_neighbors_closed U v hn e.property.2.2)
  exact (boundarySites_spec U v).mpr hv

/-- Every crossing is identified by one boundary hub and one of
its finitely enumerated original neighbors. -/
noncomputable def crossingEmbedding (U : Finset (Base d)) (r : ℕ) :
    Crossing U r ↪ ↥(boundarySites U r) × PortIndex d := by
  classical
  choose f hf he using fun v : Site d r => exact_neighbors v
  have hfind (e : Crossing U r) : ∃ i, f e.val.1 i=e.val.2 := by
    have h : e.val.2∈(lattice d r).neighborSet e.val.1 := e.property.2.2
    rwa [he] at h
  let idx (e : Crossing U r) : PortIndex d := Classical.choose (hfind e)
  have hidx (e : Crossing U r) : f e.val.1 (idx e)=e.val.2 :=
    Classical.choose_spec (hfind e)
  refine ⟨fun e => (⟨e.val.1,crossing_starts_at_boundary U r e⟩,idx e),?_⟩
  intro e g h
  have h₁ : e.val.1=g.val.1 := congrArg (fun x : ↥(boundarySites U r) × PortIndex d => x.1.val) h
  have h₂ : idx e=idx g := congrArg Prod.snd h
  apply Subtype.ext
  apply Prod.ext h₁
  exact (hidx e).symm.trans ((by rw [h₁,h₂] : f e.val.1 (idx e)=f g.val.1 (idx g)).trans (hidx g))

instance crossingFinite (U : Finset (Base d)) (r : ℕ) : Finite (Crossing U r) :=
  Finite.of_injective _ (crossingEmbedding U r).injective

theorem crossing_card_le (U : Finset (Base d)) (r : ℕ) :
    Nat.card (Crossing U r) ≤ (boundarySites U r).card*(2*(d+1)) := by
  have h := Nat.card_le_card_of_injective _ (crossingEmbedding U r).injective
  simpa [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,
    Nat.mul_add] using h

/-- The cut energy per physical site is bounded by a constant
times the boundary-hub proportion, which tends to zero. -/
theorem cube_crossing_proportion (d r : ℕ) :
    Tendsto (fun N : ℕ => (Nat.card (Crossing (cube d N) r):ℝ) /
      ((region (r:=r) (cube d N)).card:ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x:=((2*(d+1):ℕ):ℝ))).mul (cube_boundary_proportion d r)
  rw [mul_zero] at h
  apply squeeze_zero (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ h
  intro N
  have hcard : (Nat.card (Crossing (cube d N) r):ℝ) ≤
      (((boundarySites (cube d N) r).card:ℕ):ℝ) * ((2*(d+1):ℕ):ℝ) := by
    exact_mod_cast crossing_card_le (cube d N) r
  rw [← mul_div_assoc,mul_comm ((2*(d+1):ℕ):ℝ)]
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)

#print axioms cube_missing_neighbor_iff
#print axioms cube_boundary_card_le
#print axioms cube_boundary_proportion
#print axioms crossing_card_le
#print axioms cube_crossing_proportion

end AKLT.CoarseRegion
