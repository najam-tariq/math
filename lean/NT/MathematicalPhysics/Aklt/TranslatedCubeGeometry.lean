import NT.MathematicalPhysics.Aklt.CubeFrustrationFree

open Finset
open scoped BigOperators

namespace AKLT.Site

variable {d r : ℕ}

@[simp] theorem anchor_translate (w : Base d) (v : Site d r) :
    anchor (translate w v)=w+anchor v := by cases v <;> rfl

private theorem dist_le_map_iso (f : lattice d r ≃g lattice d r) (u v : Site d r) :
    (lattice d r).dist (f u) (f v) ≤ (lattice d r).dist u v := by
  obtain ⟨p,hp⟩ := (connected (d:=d) (r:=r)).exists_walk_length_eq_dist u v
  have h := SimpleGraph.dist_le (p.map f.toHom)
  simpa only [SimpleGraph.Walk.length_map,hp] using h

theorem dist_translate (w : Base d) (u v : Site d r) :
    (lattice d r).dist (translate w u) (translate w v)=(lattice d r).dist u v := by
  let e := translation (r:=r) w
  apply le_antisymm
  · exact dist_le_map_iso e u v
  · simpa only [e.symm_apply_apply] using dist_le_map_iso e.symm (e u) (e v)

end AKLT.Site

namespace AKLT.CoarseRegion

open Site

variable {d r : ℕ}

theorem mem_region_cube_of_anchor_margin (N : ℕ) (x : Site d r)
    (h : ∀ j, 0≤anchor x j ∧ anchor x j+1<(N:ℤ)) :
    x∈region (cube d N) := by
  cases x with
  | hub y =>
    apply (hub_mem_region _ _).mpr
    apply (mem_cube N y).mpr
    intro j
    have hj := h j
    change 0≤y j ∧ y j+1<(N:ℤ) at hj
    omega
  | node y a k s b =>
    apply (node_mem_region _ _ _ _ _ _).mpr
    constructor
    · apply (mem_cube N y).mpr
      intro j
      have hj := h j
      change 0≤y j ∧ y j+1<(N:ℤ) at hj
      omega
    · apply (mem_cube N (y+unit a)).mpr
      intro j
      have hj := h j
      change 0≤y j ∧ y j+1<(N:ℤ) at hj
      rw [Pi.add_apply,unit_apply]
      split_ifs <;> omega

/-- Both fixed sites can be placed arbitrarily deep in a cube by
one common lattice translation, including the complete chains of
any decorated sites. -/
theorem translated_pair_has_deep_cube (u v : Site d r) (m : ℕ) :
    ∃ (N : ℕ) (w : Base d) (p q : PhysicalProbe (cube d N) r),
      (regionIndex (cube d N) r p).val=translate w u ∧
      (regionIndex (cube d N) r q).val=translate w v ∧
      ∀ s : PhysicalProbe (cube d N) r, (s=p ∨ s=q) → ∀ j : Axis d,
        (m:ℤ)+1 ≤ anchor (regionIndex (cube d N) r s).val j ∧
        anchor (regionIndex (cube d N) r s).val j+(m:ℤ)+1 < (N:ℤ) := by
  let w : Base d := fun i => (m:ℤ)+2-min (anchor u i) (anchor v i)
  let U := translate w u
  let V := translate w v
  let f (i : Axis d) := (anchor U i).natAbs+(anchor V i).natAbs
  let M := ∑ i : Axis d, f i
  let N := M+m+3
  have hu (j : Axis d) : (m:ℤ)+1 ≤ anchor U j ∧ anchor U j+(m:ℤ)+1 < (N:ℤ) := by
    have hsmall : (anchor U j).natAbs≤M :=
      (Nat.le_add_right _ _).trans (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ j))
    have hle := le_abs_self (anchor U j)
    rw [←Int.natCast_natAbs] at hle
    have hmin := min_le_left (anchor u j) (anchor v j)
    have hval : anchor U j=(m:ℤ)+2-min (anchor u j) (anchor v j)+anchor u j := by
      rw [show U=translate w u from rfl,anchor_translate,Pi.add_apply]
    change _ ∧ _ < ((M+m+3:ℕ):ℤ)
    omega
  have hv (j : Axis d) : (m:ℤ)+1 ≤ anchor V j ∧ anchor V j+(m:ℤ)+1 < (N:ℤ) := by
    have hsmall : (anchor V j).natAbs≤M :=
      (Nat.le_add_left _ _).trans (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ j))
    have hle := le_abs_self (anchor V j)
    rw [←Int.natCast_natAbs] at hle
    have hmin := min_le_right (anchor u j) (anchor v j)
    have hval : anchor V j=(m:ℤ)+2-min (anchor u j) (anchor v j)+anchor v j := by
      rw [show V=translate w v from rfl,anchor_translate,Pi.add_apply]
    change _ ∧ _ < ((M+m+3:ℕ):ℤ)
    omega
  let u' : Region (cube d N) r := ⟨U,mem_region_cube_of_anchor_margin N U (fun j => by have h := hu j; omega)⟩
  let v' : Region (cube d N) r := ⟨V,mem_region_cube_of_anchor_margin N V (fun j => by have h := hv j; omega)⟩
  let p := (regionIndex (cube d N) r).symm u'
  let q := (regionIndex (cube d N) r).symm v'
  have hp : regionIndex (cube d N) r p=u' := (regionIndex (cube d N) r).apply_symm_apply u'
  have hq : regionIndex (cube d N) r q=v' := (regionIndex (cube d N) r).apply_symm_apply v'
  refine ⟨N,w,p,q,congrArg Subtype.val hp,congrArg Subtype.val hq,?_⟩
  intro s hs j
  rcases hs with rfl|rfl
  · rw [hp]
    exact hu j
  · rw [hq]
    exact hv j

#print axioms Site.dist_translate
#print axioms translated_pair_has_deep_cube

end AKLT.CoarseRegion
