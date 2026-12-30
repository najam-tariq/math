module

public import Witness.QuadSplitLevelSign
public import Witness.QuadSplitIndex

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement Pointwise
open QuadraticMap

namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]

/-- Projection onto the second coordinate, the second residual coordinate and
the residual part of the plane model. -/
private def planeStdProj (K E : Type) [Field K] [AddCommGroup E] [Module K E] :
    PlaneSpace K (Space K E 3) →ₗ[K] K × (Coords K 3 × E) where
  toFun v := (v.2.1, (v.2.2.2.1, v.2.2.2.2))
  map_add' x y := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> rfl
  map_smul' a x := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> rfl

/-- The standard maximal totally singular four-space of the plane model. -/
private def planeStdW (K E : Type) [Field K] [AddCommGroup E] [Module K E] :
    Submodule K (PlaneSpace K (Space K E 3)) :=
  LinearMap.ker (planeStdProj K E)

private theorem mem_planeStdW {v : PlaneSpace K (Space K E 3)} :
    v ∈ planeStdW K E ↔ v.2.1 = 0 ∧ v.2.2.2.1 = 0 ∧ v.2.2.2.2 = 0 := by
  constructor
  · intro hv
    have h : planeStdProj K E v = 0 := hv
    have h1 : v.2.1 = 0 := by simpa [planeStdProj] using congrArg Prod.fst h
    have h2 : v.2.2.2.1 = 0 := by
      simpa [planeStdProj] using congrArg (fun z : Coords K 3 × E => z.1) (congrArg Prod.snd h)
    have h3 : v.2.2.2.2 = 0 := by
      simpa [planeStdProj] using congrArg (fun z : Coords K 3 × E => z.2) (congrArg Prod.snd h)
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    change planeStdProj K E v = 0
    apply Prod.ext
    · exact h1
    · apply Prod.ext
      · exact h2
      · exact h3

private theorem planeStdW_total_singular (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0) :
    ∀ x ∈ planeStdW (K := K) (E := E), plane (form Q 3) x = 0 := by
  intro x hx
  obtain ⟨hb, hy, he⟩ := (mem_planeStdW (K := K) (E := E)).mp hx
  rw [plane_eval]
  rw [hb, mul_zero, zero_add]
  rw [form_apply]
  rw [hy, he]
  simp

private theorem finrank_planeStdW (hfin : Module.finrank K E = 0) :
    Module.finrank K (planeStdW (K := K) (E := E)) = 4 := by
  haveI : Module.Finite K E := Module.Finite.of_finite
  let φ := planeStdProj K E
  have hker : planeStdW (K := K) (E := E) = LinearMap.ker φ := rfl
  have hsurj : Function.Surjective φ := by
    intro y
    rcases y with ⟨b, yc, e⟩
    refine ⟨(0, (b, (0, (yc, e)))), ?_⟩
    rfl
  have h := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
  have hdom : Module.finrank K (PlaneSpace K (Space K E 3)) = 8 := by
    change Module.finrank K (K × (K × Space K E 3)) = 8
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      space_finrank (K := K) (E := E) 3, hfin]
  have hcod : Module.finrank K (K × (Coords K 3 × E)) = 4 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
    have hc3 : Module.finrank K (Coords K 3) = 3 := by simp [Coords]
    rw [hc3, hfin]
  rw [hker]
  omega

private theorem planeStdW_map_le (Q : QuadraticForm K E) (u : Kˣ) :
    (planeStdW (K := K) (E := E)).map
        ((planeScalOrth (form Q 3) u).val : PlaneSpace K (Space K E 3) →ₗ[K] _) ≤
      planeStdW (K := K) (E := E) := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
  obtain ⟨hb, hy, he⟩ := (mem_planeStdW (K := K) (E := E)).mp hv
  change (planeScalOrth (form Q 3) u).val v ∈ planeStdW (K := K) (E := E)
  rw [mem_planeStdW (K := K) (E := E)]
  rw [show (planeScalOrth (form Q 3) u).val v =
      ((u : K) * v.1, (((u⁻¹ : Kˣ) : K) * v.2.1, v.2.2)) from
    planeScalOrth_apply (form Q 3) u v]
  refine ⟨?_, hy, he⟩
  change ((u⁻¹ : Kˣ) : K) * v.2.1 = 0
  rw [hb, mul_zero]

private theorem planeStdW_map_ge (Q : QuadraticForm K E) (u : Kˣ) :
    planeStdW (K := K) (E := E) ≤
      (planeStdW (K := K) (E := E)).map
        ((planeScalOrth (form Q 3) u).val : PlaneSpace K (Space K E 3) →ₗ[K] _) := by
  intro w hw
  refine Submodule.mem_map.mpr
    ⟨((planeScalOrth (form Q 3) u)⁻¹).val w, ?_, ?_⟩
  · obtain ⟨hb, hy, he⟩ := (mem_planeStdW (K := K) (E := E)).mp hw
    rw [mem_planeStdW (K := K) (E := E)]
    rw [planeScalOrth_inv_apply (form Q 3) u w.1 w.2.1 w.2.2]
    refine ⟨?_, hy, he⟩
    change (u : K) * w.2.1 = 0
    rw [hb, mul_zero]
  · change (planeScalOrth (form Q 3) u).val
      (((planeScalOrth (form Q 3) u)⁻¹).val w) = w
    exact (planeScalOrth (form Q 3) u).val.apply_symm_apply w

private theorem planeStdW_map_planeScalOrth (Q : QuadraticForm K E) (u : Kˣ) :
    (planeStdW (K := K) (E := E)).map
        ((planeScalOrth (form Q 3) u).val : PlaneSpace K (Space K E 3) →ₗ[K] _) =
      planeStdW (K := K) (E := E) :=
  le_antisymm (planeStdW_map_le Q u) (planeStdW_map_ge Q u)

section ActionHelpers

variable {V : Type} [AddCommGroup V] [Module K V]

private theorem map_one_orth (q : QuadraticForm K V) (W : Submodule K V) :
    W.map ((1 : orth q).val : V →ₗ[K] V) = W := by
  have h : ((1 : orth q).val : V →ₗ[K] V) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    rfl
  rw [h, Submodule.map_id]

private theorem map_mul_orth (q : QuadraticForm K V) (g h : orth q)
    (W : Submodule K V) :
    W.map ((g * h).val : V →ₗ[K] V) =
      (W.map (h.val : V →ₗ[K] V)).map (g.val : V →ₗ[K] V) := by
  have hcomp : ((g * h).val : V →ₗ[K] V) =
      ((g.val : V →ₗ[K] V)).comp (h.val : V →ₗ[K] V) := by
    apply LinearMap.ext
    intro x
    exact act_mul q g h x
  rw [hcomp]
  exact Submodule.map_comp (h.val : V →ₗ[K] V) (g.val : V →ₗ[K] V) W

private theorem map_inv_cancel_orth (q : QuadraticForm K V) (g : orth q)
    (W : Submodule K V) :
    (W.map (g.val : V →ₗ[K] V)).map ((g⁻¹).val : V →ₗ[K] V) = W := by
  have hcomp : (((g⁻¹).val : V →ₗ[K] V)).comp (g.val : V →ₗ[K] V) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have hinv : (g⁻¹ : orth q).val = g.val.symm := rfl
    change (g⁻¹).val (g.val x) = x
    rw [hinv]
    exact g.val.symm_apply_apply x
  rw [← Submodule.map_comp (g.val : V →ₗ[K] V) ((g⁻¹).val : V →ₗ[K] V) W]
  -- check orientation below if needed
  rw [hcomp, Submodule.map_id]

private theorem map_inv_cancel_orth' (q : QuadraticForm K V) (g : orth q)
    (W : Submodule K V) :
    (W.map ((g⁻¹).val : V →ₗ[K] V)).map (g.val : V →ₗ[K] V) = W := by
  have hcomp : ((g.val : V →ₗ[K] V)).comp ((g⁻¹).val : V →ₗ[K] V) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have h := act_mul q g g⁻¹ x
    rw [mul_inv_cancel] at h
    have h1 : (1 : orth q).val x = x := rfl
    rw [h1] at h
    exact h.symm
  rw [← Submodule.map_comp ((g⁻¹).val : V →ₗ[K] V) (g.val : V →ₗ[K] V) W]
  rw [hcomp, Submodule.map_id]

/-- Stabilizer in the orthogonal group of a subspace. -/
private def stabSub (q : QuadraticForm K V) (W : Submodule K V) : Subgroup (orth q) where
  carrier := {g | W.map (g.val : V →ₗ[K] V) = W}
  one_mem' := map_one_orth q W
  mul_mem' := by
    intro g h hg hh
    change W.map ((g * h).val : V →ₗ[K] V) = W
    rw [map_mul_orth q g h W, hh, hg]
  inv_mem' := by
    intro g hg
    change W.map ((g⁻¹).val : V →ₗ[K] V) = W
    have h := map_inv_cancel_orth q g W
    rwa [hg] at h

private theorem mem_stabSub (q : QuadraticForm K V) (W : Submodule K V)
    (g : orth q) :
    g ∈ stabSub q W ↔ W.map (g.val : V →ₗ[K] V) = W := Iff.rfl

end ActionHelpers

theorem plane_orbit_cover_odd (Q : QuadraticForm K E)
    (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0) (h2 : (2 : K) ≠ 0)
    {W0 W1 W : Submodule K (PlaneSpace K (Space K E 3))}
    (hW0tot : ∀ x ∈ W0, plane (form Q 3) x = 0) (hW0d : Module.finrank K W0 = 4)
    (hW1tot : ∀ x ∈ W1, plane (form Q 3) x = 0) (hW1d : Module.finrank K W1 = 4)
    (hsep : W1 ∉ orbitSet (plane (form Q 3)) W0)
    (hWtot : ∀ x ∈ W, plane (form Q 3) x = 0) (hWd : Module.finrank K W = 4) :
    W ∈ orbitSet (plane (form Q 3)) W0 ∨
      W ∈ orbitSet (plane (form Q 3)) W1 := by
  classical
  let V := PlaneSpace K (Space K E 3)
  let q := plane (form Q 3)
  let G := orth q
  let N := Omega q
  let H0 := stabSub q W0
  let M := N ⊔ H0
  obtain ⟨c, hc⟩ := exists_nonsquare_unit (K := K) h2
  let hs : G := planeScalOrth (form Q 3) c
  have hs_not : hs ∉ N :=
    planeScalOrth_not_mem_omega_of_nonsquare_finite (Q := Q) hfin h2 c hc
  have hWstd_tot : ∀ x ∈ planeStdW (K := K) (E := E), q x = 0 :=
    planeStdW_total_singular (Q := Q) hfin
  have hWstd_d : Module.finrank K (planeStdW (K := K) (E := E)) = 4 :=
    finrank_planeStdW (K := K) (E := E) hfin
  obtain ⟨g0, hg0⟩ :=
    plane_orth_transitive (Q := Q) hfin hWstd_tot hW0tot hWstd_d hW0d
  let h0 : G := g0 * hs * g0⁻¹
  have h0_not : h0 ∉ N := by
    intro hmem
    apply hs_not
    have hconj : g0⁻¹ * h0 * g0 ∈ N := by
      have := Subgroup.Normal.conj_mem (H:=N) h0 hmem g0⁻¹
      simpa using this
    have heq : g0⁻¹ * h0 * g0 = hs := by
      dsimp only [h0]
      group
    rwa [heq] at hconj
  have hg0_inv : W0.map ((g0⁻¹).val : V →ₗ[K] V) =
      planeStdW (K := K) (E := E) := by
    have h := congrArg (fun U : Submodule K V =>
      U.map ((g0⁻¹).val : V →ₗ[K] V)) hg0
    try dsimp only at h
    rw [map_inv_cancel_orth q g0 (planeStdW (K := K) (E := E))] at h
    exact h.symm
  have h0_stab : W0.map (h0.val : V →ₗ[K] V) = W0 := by
    have hm := map_mul_orth q (g0 * hs) g0⁻¹ W0
    have hm' : W0.map (h0.val : V →ₗ[K] V) =
        (W0.map ((g0⁻¹).val : V →ₗ[K] V)).map ((g0 * hs).val : V →ₗ[K] V) := by
      simpa only [h0] using hm
    rw [hm', hg0_inv]
    have hm2 := map_mul_orth q g0 hs (planeStdW (K := K) (E := E))
    rw [hm2, planeStdW_map_planeScalOrth (Q := Q) c, hg0]
  have h0_memH : h0 ∈ H0 := (mem_stabSub q W0 h0).mpr h0_stab
  have h0_memM : h0 ∈ M := Subgroup.mem_sup_right h0_memH
  have hNindex_le : N.index ≤ 4 := by
    have hdvd := omega_index_plane_dvd_four_of_odd (Q := Q) ha hfin h2
    exact Nat.le_of_dvd (by norm_num : 0 < 4) hdvd
  have hrel_ge : 2 ≤ N.relIndex M := by
    have hpos : 0 < N.relIndex M := by
      rw [Subgroup.relIndex, Subgroup.index_eq_card]
      haveI : Nonempty (M ⧸ N.subgroupOf M) := ⟨QuotientGroup.mk 1⟩
      exact Nat.card_pos
    by_contra hlt
    have hrel_eq1 : N.relIndex M = 1 := by omega
    have hle : M ≤ N := (Subgroup.relIndex_eq_one).mp hrel_eq1
    exact h0_not (hle h0_memM)
  have hMindex_le : M.index ≤ 2 := by
    have hmul := Subgroup.relIndex_mul_index (le_sup_left : N ≤ M)
    have h2le : 2 * M.index ≤ N.index := by
      rw [← hmul]
      exact Nat.mul_le_mul_right M.index hrel_ge
    omega
  obtain ⟨g1, hg1⟩ :=
    plane_orth_transitive (Q := Q) hfin hWstd_tot hW1tot hWstd_d hW1d
  let g10 : G := g1 * g0⁻¹
  have hg10 : W0.map (g10.val : V →ₗ[K] V) = W1 := by
    have hm := map_mul_orth q g1 g0⁻¹ W0
    have hm' : W0.map (g10.val : V →ₗ[K] V) =
        (W0.map ((g0⁻¹).val : V →ₗ[K] V)).map (g1.val : V →ₗ[K] V) := by
      simpa only [g10] using hm
    rw [hm', hg0_inv]
    exact hg1
  have hg10_notM : g10 ∉ M := by
    intro hmem
    rw [Subgroup.mem_sup_of_normal_left (s := N) (t := H0)] at hmem
    obtain ⟨n, hn, hh, hhh, heq⟩ := hmem
    apply hsep
    refine ⟨⟨n, hn⟩, ?_⟩
    have hstabh : W0.map (hh.val : V →ₗ[K] V) = W0 := (mem_stabSub q W0 hh).mp hhh
    have hval : ((⟨n, hn⟩ : Omega q).val.val : V →ₗ[K] V) =
        (n.val : V →ₗ[K] V) := rfl
    rw [hval]
    calc W1 = W0.map (g10.val : V →ₗ[K] V) := hg10.symm
      _ = W0.map ((n * hh).val : V →ₗ[K] V) := by rw [← heq]
      _ = (W0.map (hh.val : V →ₗ[K] V)).map (n.val : V →ₗ[K] V) :=
            map_mul_orth q n hh W0
      _ = W0.map (n.val : V →ₗ[K] V) := by rw [hstabh]
  have hMindex_ne1 : M.index ≠ 1 := by
    intro h1
    apply hg10_notM
    rw [Subgroup.index_eq_one.mp h1]
    trivial
  have hMindex_eq2 : M.index = 2 := by
    have hpos : 0 < M.index := by
      rw [Subgroup.index_eq_card]
      haveI : Nonempty (G ⧸ M) := ⟨QuotientGroup.mk 1⟩
      exact Nat.card_pos
    omega
  obtain ⟨a, haM, ha⟩ :=
    (Subgroup.index_eq_two_iff_exists_notMem_and').mp hMindex_eq2
  obtain ⟨gw, hgw⟩ :=
    plane_orth_transitive (Q := Q) hfin hWstd_tot hWtot hWstd_d hWd
  let g : G := gw * g0⁻¹
  have hg : W0.map (g.val : V →ₗ[K] V) = W := by
    have hm := map_mul_orth q gw g0⁻¹ W0
    have hm' : W0.map (g.val : V →ₗ[K] V) =
        (W0.map ((g0⁻¹).val : V →ₗ[K] V)).map (gw.val : V →ₗ[K] V) := by
      simpa only [g] using hm
    rw [hm', hg0_inv]
    exact hgw
  by_cases hgM : g ∈ M
  · left
    rw [Subgroup.mem_sup_of_normal_left (s := N) (t := H0)] at hgM
    obtain ⟨n, hn, hh, hhh, heq⟩ := hgM
    refine ⟨⟨n, hn⟩, ?_⟩
    have hstabh : W0.map (hh.val : V →ₗ[K] V) = W0 := (mem_stabSub q W0 hh).mp hhh
    have hval : ((⟨n, hn⟩ : Omega q).val.val : V →ₗ[K] V) =
        (n.val : V →ₗ[K] V) := rfl
    rw [hval]
    calc W = W0.map (g.val : V →ₗ[K] V) := hg.symm
      _ = W0.map ((n * hh).val : V →ₗ[K] V) := by rw [← heq]
      _ = (W0.map (hh.val : V →ₗ[K] V)).map (n.val : V →ₗ[K] V) :=
            map_mul_orth q n hh W0
      _ = W0.map (n.val : V →ₗ[K] V) := by rw [hstabh]
  · right
    have hag : a * g ∈ M := (ha g).resolve_right hgM
    have hag10 : a * g10 ∈ M := (ha g10).resolve_right hg10_notM
    let m : G := (a * g10)⁻¹ * (a * g)
    have hmM : m ∈ M := M.mul_mem (M.inv_mem hag10) hag
    have hgm : g = g10 * m := by
      dsimp only [m]
      group
    rw [Subgroup.mem_sup_of_normal_left (s := N) (t := H0)] at hmM
    obtain ⟨n, hn, hh, hhh, hmeq⟩ := hmM
    refine ⟨⟨g10 * n * g10⁻¹,
      Subgroup.Normal.conj_mem (H:=N) n hn g10⟩, ?_⟩
    have hstabh : W0.map (hh.val : V →ₗ[K] V) = W0 := (mem_stabSub q W0 hh).mp hhh
    have hval : ((⟨g10 * n * g10⁻¹,
        Subgroup.Normal.conj_mem (H:=N) n hn g10⟩ :
        Omega q).val.val : V →ₗ[K] V) =
        ((g10 * n * g10⁻¹).val : V →ₗ[K] V) := rfl
    rw [hval]
    calc W = W0.map (g.val : V →ₗ[K] V) := hg.symm
      _ = W0.map ((g10 * (n * hh)).val : V →ₗ[K] V) := by rw [hgm, ← hmeq]
      _ = (W0.map ((n * hh).val : V →ₗ[K] V)).map (g10.val : V →ₗ[K] V) :=
            map_mul_orth q g10 (n * hh) W0
      _ = (W0.map (n.val : V →ₗ[K] V)).map (g10.val : V →ₗ[K] V) := by
            rw [map_mul_orth q n hh W0, hstabh]
      _ = W0.map ((g10 * n).val : V →ₗ[K] V) :=
            (map_mul_orth q g10 n W0).symm
      _ = W1.map ((g10 * n * g10⁻¹).val : V →ₗ[K] V) := by
            have hk := map_mul_orth q (g10 * n * g10⁻¹) g10 W0
            have h4 : ((g10 * n * g10⁻¹) * g10 : ↥(orth q)) = g10 * n := by group
            rw [h4, hg10] at hk
            exact hk

#print axioms plane_orbit_cover_odd

end
end HS.AlmostSimple.Quadratic
