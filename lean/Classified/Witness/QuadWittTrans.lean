module

public import Witness.QuadSplitCocycle

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
open QuadraticMap

namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

/-- A nondegenerate quadratic form is regular: a singular vector orthogonal
to everything vanishes. -/
theorem regular_of_nondeg (q : QuadraticForm K V) (hnd : Nondeg q) : Regular q := by
  intro x hx horth
  by_contra hx0
  obtain ⟨y, hy⟩ := hnd x hx0
  exact hy (horth y)

theorem hyper_pair_exists (q : QuadraticForm K V) (hnd : Nondeg q) {w : V}
    (hw : q w = 0) (hw0 : w ≠ 0) :
    ∃ f : V, q f = 0 ∧ polar q w f = 1 := by
  obtain ⟨u, hu⟩ := hnd w hw0
  let c : K := polar q w u
  have hc : c ≠ 0 := hu
  let a : K := -(q u) / c
  let f : V := c⁻¹ • (u + a • w)
  have hpw : polar q u (a • w) = a • c := by
    rw [QuadraticMap.polar_smul_right, QuadraticMap.polar_comm q u w]
  have hfw : polar q w f = 1 := by
    dsimp only [f]
    rw [QuadraticMap.polar_smul_right, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hw, smul_zero, smul_zero, add_zero]
    change c⁻¹ * c = 1
    exact inv_mul_cancel₀ hc
  have h1 : q (u + a • w) = 0 := by
    rw [QuadraticMap.map_add q u (a • w), QuadraticMap.map_smul, hw, smul_zero, hpw]
    have h2 : q u + a * c = 0 := by
      change q u + (-(q u) / c) * c = 0
      field_simp [hc]
      ring
    simpa [smul_eq_mul] using h2
  have hqf : q f = 0 := by
    dsimp only [f]
    rw [QuadraticMap.map_smul, h1, smul_zero]
  exact ⟨f, hqf, hfw⟩

theorem polar_zero_left (q : QuadraticForm K V) (y : V) : polar q 0 y = 0 := by
  simp [QuadraticMap.polar]

theorem polar_zero_right (q : QuadraticForm K V) (x : V) : polar q x 0 = 0 := by
  simp [QuadraticMap.polar]

theorem linearIndependent_hyperbolic_pair (q : QuadraticForm K V) {w f : V}
    (hw : q w = 0) (hwf : polar q w f = 1) : LinearIndependent K ![w, f] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 : polar q (s • w + t • f) w = 0 := by
    rw [hst, polar_zero_left]
  have h2 : polar q (s • w + t • f) w = t := by
    rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_self, hw,
      QuadraticMap.polar_comm q f w, hwf]
    simp
  have ht : t = 0 := by rw [← h2, h1]
  have h3 : polar q (s • w + t • f) f = 0 := by
    rw [hst, polar_zero_left]
  have h4 : polar q (s • w + t • f) f = s := by
    rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_left, ht, zero_smul, hwf]
    simp
  have hs : s = 0 := by rw [← h4, h3]
  exact ⟨hs, ht⟩

theorem range_hyperbolic_pair (w f : V) : Set.range ![w, f] = {w, f} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem finrank_span_hyperbolic_pair (q : QuadraticForm K V) {w f : V}
    (hw : q w = 0) (hwf : polar q w f = 1) :
    Module.finrank K (Submodule.span K {w, f}) = 2 := by
  have hb := linearIndependent_hyperbolic_pair q hw hwf
  have h := finrank_span_eq_card hb
  rw [range_hyperbolic_pair w f, Fintype.card_fin] at h
  exact h

theorem polar_comb_left (q : QuadraticForm K V) {w f : V}
    (hw : q w = 0) (hwf : polar q w f = 1) (a b : K) :
    polar q (a • w + b • f) w = b := by
  rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_self, hw,
    QuadraticMap.polar_comm q f w, hwf]
  simp

theorem polar_comb_right (q : QuadraticForm K V) {w f : V}
    (hf : q f = 0) (hwf : polar q w f = 1) (a b : K) :
    polar q (a • w + b • f) f = a := by
  rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_self, hf, hwf]
  simp

variable [Finite K] [Finite V]

theorem span_hyperbolic_inf_perp (q : QuadraticForm K V) (hnd : Nondeg q) {w f : V}
    (hw : q w = 0) (hf : q f = 0) (hwf : polar q w f = 1) :
    Submodule.span K {w, f} ⊓ perpSub q (Submodule.span K {w, f}) = ⊥ := by
  let H : Submodule K V := Submodule.span K {w, f}
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_inf] at hx
  obtain ⟨hxH, hxU⟩ := hx
  rw [Submodule.mem_span_pair] at hxH
  obtain ⟨a, b, rfl⟩ := hxH
  rw [mem_perp_iff] at hxU
  have hwmem : w ∈ H := by
    rw [Submodule.mem_span_pair]
    exact ⟨1, 0, by simp⟩
  have hfmem : f ∈ H := by
    rw [Submodule.mem_span_pair]
    exact ⟨0, 1, by simp⟩
  have h1 : polar q (a • w + b • f) w = 0 := hxU w hwmem
  have h2 : polar q (a • w + b • f) f = 0 := hxU f hfmem
  rw [polar_comb_left q hw hwf a b] at h1
  rw [polar_comb_right q hf hwf a b] at h2
  rw [h1, h2]
  simp

theorem span_hyperbolic_isCompl (q : QuadraticForm K V) (hnd : Nondeg q) {w f : V}
    (hw : q w = 0) (hf : q f = 0) (hwf : polar q w f = 1) :
    IsCompl (Submodule.span K {w, f}) (perpSub q (Submodule.span K {w, f})) := by
  let H : Submodule K V := Submodule.span K {w, f}
  let U : Submodule K V := perpSub q H
  haveI : Module.Finite K V := Module.Finite.of_finite
  have hdisj : H ⊓ U = ⊥ := span_hyperbolic_inf_perp q hnd hw hf hwf
  have hHfin : Module.finrank K H = 2 := finrank_span_hyperbolic_pair q hw hwf
  have hUfin : Module.finrank K U + Module.finrank K H = Module.finrank K V :=
    finrank_perpSub q hnd H
  have hsup : H ⊔ U = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq H U
    have hbot : Module.finrank K (⊥ : Submodule K V) = 0 := by
      rw [Submodule.finrank_eq_zero]
    rw [hdisj, hbot, add_zero, hHfin] at h
    have h2 : Module.finrank K U + Module.finrank K H = Module.finrank K V := hUfin
    omega
  exact isCompl_iff.mpr ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr hsup⟩

theorem polar_restrict_apply (q : QuadraticForm K V) (U : Submodule K V) (x y : U) :
    polar (q.restrict U) x y = polar q x.val y.val := by
  simp [QuadraticMap.restrict, QuadraticMap.polar]

theorem nondeg_restrict_perp_of_isCompl (q : QuadraticForm K V) (hnd : Nondeg q)
    (H : Submodule K V) (hcomp : IsCompl H (perpSub q H)) :
    Nondeg (q.restrict (perpSub q H)) := by
  intro x hx
  have hxval : (x : V) ≠ 0 := by
    intro h0
    apply hx
    exact Subtype.ext h0
  obtain ⟨y0, hy0⟩ := hnd x.val hxval
  let U : Submodule K V := perpSub q H
  let e := Submodule.prodEquivOfIsCompl H U hcomp
  let h : H := (e.symm y0).1
  let u : U := (e.symm y0).2
  have hy0eq : y0 = (h : V) + (u : V) := by
    have hc := Submodule.coe_prodEquivOfIsCompl' H U hcomp (e.symm y0)
    rw [show e (e.symm y0) = y0 from e.apply_symm_apply y0] at hc
    exact hc
  have hxorth : polar q x.val (h : V) = 0 := by
    exact (mem_perp_iff q x.val H).mp x.property h.val h.property
  have hpu : polar q x.val (u : V) ≠ 0 := by
    have h1 : polar q x.val y0 = polar q x.val (u : V) := by
      rw [hy0eq, QuadraticMap.polar_add_right, hxorth, zero_add]
    rwa [← h1]
  refine ⟨u, ?_⟩
  rw [polar_restrict_apply, Subtype.coe_mk]
  exact hpu



variable [Finite K] [Finite V]

theorem lift_restrict_orth (q : QuadraticForm K V) (hnd : Nondeg q)
    (H : Submodule K V) (hcomp : IsCompl H (perpSub q H))
    (k : orth (q.restrict (perpSub q H))) :
    ∃ G : orth q,
      (∀ h : H, (G : V →ₗ[K] V) (h : V) = (h : V)) ∧
      (∀ u : perpSub q H, (G : V →ₗ[K] V) (u : V) = ((k : perpSub q H →ₗ[K] perpSub q H) u : V)) ∧
      (∀ x : V, q ((G : V →ₗ[K] V) x) = q x) := by
  let e := Submodule.prodEquivOfIsCompl H (perpSub q H) hcomp
  let f : (H × (perpSub q H)) ≃ₗ[K] (H × (perpSub q H)) :=
    LinearEquiv.prodCongr (LinearEquiv.refl K H) (k.val : (perpSub q H) ≃ₗ[K] (perpSub q H))
  let G : V ≃ₗ[K] V := (e.symm.trans f).trans e
  have e_symm_H : ∀ h : H, e.symm (h : V) = (h, 0) := by
    intro h
    apply e.injective
    rw [e.apply_symm_apply]
    have hc := Submodule.coe_prodEquivOfIsCompl' H (perpSub q H) hcomp (h, (0 : (perpSub q H)))
    rw [hc]
    simp
  have e_symm_U : ∀ u : (perpSub q H), e.symm (u : V) = (0, u) := by
    intro u
    apply e.injective
    rw [e.apply_symm_apply]
    have hc := Submodule.coe_prodEquivOfIsCompl' H (perpSub q H) hcomp ((0 : H), u)
    rw [hc]
    simp
  have e_apply : ∀ (h : H) (u : (perpSub q H)), (e (h, u) : V) = (h : V) + (u : V) := by
    intro h u
    exact Submodule.coe_prodEquivOfIsCompl' H (perpSub q H) hcomp (h, u)
  have decomp : ∀ x : V, x = ((e.symm x).1 : V) + ((e.symm x).2 : V) := by
    intro x
    have hc := Submodule.coe_prodEquivOfIsCompl' H (perpSub q H) hcomp (e.symm x)
    rw [e.apply_symm_apply] at hc
    exact hc
  have hGH : ∀ h : H, G (h : V) = (h : V) := by
    intro h
    change e (f (e.symm (h : V))) = (h : V)
    rw [e_symm_H h]
    have hf0 : f (h, (0 : (perpSub q H))) = (h, (0 : (perpSub q H))) := by
      change (h, k.val 0) = (h, 0)
      rw [map_zero]
    rw [hf0, e_apply h 0]
    simp
  have hGU : ∀ u : (perpSub q H), G (u : V) = (k.val u : V) := by
    intro u
    change e (f (e.symm (u : V))) = (k.val u : V)
    rw [e_symm_U u]
    have hf1 : f ((0 : H), u) = ((0 : H), k.val u) := by
      rfl
    rw [hf1, e_apply 0 (k.val u)]
    simp
  have hcross : ∀ (a : H) (b : (perpSub q H)), polar q (a : V) (b : V) = 0 := by
    intro a b
    exact (mem_perp_iff q (b : V) H).mp b.property (a : V) a.property |> fun h => by
      rw [polar_comm]; exact h
  have hqsum : ∀ (a : H) (b : (perpSub q H)), q ((a : V) + (b : V)) = q (a : V) + q (b : V) := by
    intro a b
    rw [QuadraticMap.map_add q (a : V) (b : V), hcross a b, add_zero]
  have hqG : ∀ x : V, q (G x) = q x := by
    intro x
    let z := e.symm x
    have hx : x = (z.1 : V) + (z.2 : V) := by
      have hc := Submodule.coe_prodEquivOfIsCompl' H (perpSub q H) hcomp z
      have hz : e z = x := by
        dsimp only [z]
        exact e.apply_symm_apply x
      rw [hz] at hc
      exact hc
    have hGx : G x = (z.1 : V) + ((k.val z.2 : perpSub q H) : V) := by
      change e (f z) = _
      have hfz : f z = (z.1, k.val z.2) := rfl
      rw [hfz, e_apply]
    rw [hGx, hx, hqsum z.1 z.2, hqsum z.1 (k.val z.2)]
    congr 1
    exact k.property z.2
  refine ⟨⟨G, hqG⟩, hGH, hGU, hqG⟩



theorem orth_transitive_max_total_singular (m : ℕ) :
    ∀ {V : Type} [AddCommGroup V] [Module K V] [Finite V]
      (q : QuadraticForm K V), Nondeg q → Module.finrank K V = 2 * m →
      ∀ W W' : Submodule K V,
        (∀ x ∈ W, q x = 0) → (∀ x ∈ W', q x = 0) →
        Module.finrank K W = m → Module.finrank K W' = m →
        ∃ g : orth q, W.map ((g : V ≃ₗ[K] V) : V →ₗ[K] V) = W' := by
  induction m with
  | zero =>
    intro V _ _ _ q hnd hfin W W' hW hW' hWd hW'd
    have hW0 : W = ⊥ := by
      rw [← Submodule.finrank_eq_zero]
      exact hWd
    have hW'0 : W' = ⊥ := by
      rw [← Submodule.finrank_eq_zero]
      exact hW'd
    refine ⟨1, ?_⟩
    rw [hW0, hW'0]
    simp
  | succ m ih =>
    intro V _ _ _ q hnd hfin W W' hW hW' hWd hW'd
    haveI : Module.Finite K V := Module.Finite.of_finite
    have hWne : W ≠ ⊥ := by
      intro hbot
      have h0 : Module.finrank K W = 0 := by
        rw [Submodule.finrank_eq_zero]
        exact hbot
      omega
    haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
    obtain ⟨w0, hw0⟩ := exists_ne (0 : W)
    let w : V := w0.val
    have hw : q w = 0 := hW w w0.property
    have hw0' : w ≠ 0 := fun h => hw0 (Subtype.ext h)
    have hW'ne : W' ≠ ⊥ := by
      intro hbot
      have h0 : Module.finrank K W' = 0 := by
        rw [Submodule.finrank_eq_zero]
        exact hbot
      omega
    haveI : Nontrivial W' := Submodule.nontrivial_iff_ne_bot.mpr hW'ne
    obtain ⟨w1, hw1⟩ := exists_ne (0 : W')
    let w' : V := w1.val
    have hw' : q w' = 0 := hW' w' w1.property
    have hw'0' : w' ≠ 0 := fun h => hw1 (Subtype.ext h)
    have hw'w1 : w' ∈ W' := w1.property
    obtain ⟨g0, hg0⟩ := transitive q (regular_of_nondeg q hnd) hw hw0' hw' hw'0'
    let W1 : Submodule K V := W.map ((g0 : V ≃ₗ[K] V) : V →ₗ[K] V)
    have hW1sing : ∀ x ∈ W1, q x = 0 := by
      rintro x ⟨y, hy, rfl⟩
      change q (((g0 : V ≃ₗ[K] V) : V →ₗ[K] V) y) = 0
      change q (g0.val y) = 0
      rw [g0.property y]
      exact hW y hy
    have hW1dim : Module.finrank K W1 = m + 1 := by
      dsimp only [W1]
      rw [LinearEquiv.finrank_map_eq, hWd]
    have hw'W1 : w' ∈ W1 := by
      refine ⟨w, w0.property, ?_⟩
      exact hg0
    obtain ⟨f, hf, hwf⟩ := hyper_pair_exists q hnd hw' hw'0'
    let H : Submodule K V := Submodule.span K {w', f}
    let U : Submodule K V := perpSub q H
    have hHfin : Module.finrank K H = 2 := by
      dsimp only [H]
      exact finrank_span_hyperbolic_pair q hw' hwf
    have hHcompl : IsCompl H U := by
      dsimp only [H, U]
      exact span_hyperbolic_isCompl q hnd hw' hf hwf
    have hUfin : Module.finrank K U = 2 * m := by
      have hperp := finrank_perpSub q hnd H
      rw [hHfin, hfin] at hperp
      dsimp only [U]
      omega
    have hndU : Nondeg (q.restrict U) := by
      dsimp only [U]
      exact nondeg_restrict_perp_of_isCompl q hnd H hHcompl
    have hUcompl' : IsCompl H (perpSub q H) := by
      simpa [U] using hHcompl
    let e := Submodule.prodEquivOfIsCompl H U hHcompl
    have decomp : ∀ x : V, x = ((e.symm x).1 : V) + ((e.symm x).2 : V) := by
      intro x
      have hc := Submodule.coe_prodEquivOfIsCompl' H U hHcompl (e.symm x)
      have hx : e (e.symm x) = x := e.apply_symm_apply x
      rw [hx] at hc
      exact hc
    let projU : V →ₗ[K] U := (LinearMap.snd K H U).comp e.symm.toLinearMap
    have projU_apply : ∀ x : V, projU x = (e.symm x).2 := fun x => rfl
    have projU_eq_self : ∀ (x : V) (hx : x ∈ U), projU x = ⟨x, hx⟩ := by
      intro x hx
      apply Subtype.ext
      change ((e.symm x).2 : V) = x
      have hd := decomp x
      have hdel : ((e.symm x).1 : V) = 0 := by
        apply Submodule.disjoint_def.mp hHcompl.disjoint
        · exact (e.symm x).1.property
        · have hsub : ((e.symm x).1 : V) = x - ((e.symm x).2 : V) := by
            rw [eq_sub_iff_add_eq]
            exact hd.symm
          rw [hsub]
          exact U.sub_mem hx (e.symm x).2.property
      have hu : ((e.symm x).2 : V) = x := by
        have hx0 : x = ((e.symm x).2 : V) := by simpa [hdel] using hd
        exact hx0.symm
      exact hu
    have projU_zero_of_mem_H : ∀ (x : V), x ∈ H → projU x = 0 := by
      intro x hx
      apply Subtype.ext
      change ((e.symm x).2 : V) = 0
      have hd := decomp x
      have hmem : ((e.symm x).2 : V) ∈ H := by
        have hsub : ((e.symm x).2 : V) = x - ((e.symm x).1 : V) := by
          rw [eq_sub_iff_add_eq, add_comm]
          exact hd.symm
        rw [hsub]
        exact H.sub_mem hx (e.symm x).1.property
      exact Submodule.disjoint_def.mp hHcompl.disjoint _ hmem (e.symm x).2.property
    have mem_H_of_projU_eq_zero : ∀ (x : V), projU x = 0 → x ∈ H := by
      intro x hx
      have h2 : ((e.symm x).2 : V) = 0 := by
        have := congrArg (fun z : U => (z : V)) hx
        simpa [projU] using this
      rw [decomp x, h2, add_zero]
      exact (e.symm x).1.property
    have hHcomp_of_total : ∀ (W0 : Submodule K V),
        (∀ x ∈ W0, q x = 0) → w' ∈ W0 →
        ∀ x ∈ W0, ∃ a : K, ((e.symm x).1 : V) = a • w' := by
      intro W0 hsing hwmem x hx
      have horth : polar q x w' = 0 := by
        have hxw : x + w' ∈ W0 := W0.add_mem hx hwmem
        have h0 := hsing _ hxw
        have h0x := hsing _ hx
        rw [QuadraticMap.map_add q x w', h0x, hw', zero_add, zero_add] at h0
        exact h0
      let h : H := (e.symm x).1
      let u : U := (e.symm x).2
      have hxdec : x = (h : V) + (u : V) := by
        dsimp only [h, u]
        exact decomp x
      have hh : (h : V) ∈ H := h.property
      rw [Submodule.mem_span_pair] at hh
      obtain ⟨a, b, hab⟩ := hh
      have huorth : polar q (u : V) w' = 0 :=
        (mem_perp_iff q (u : V) H).mp u.property w' (by
          rw [Submodule.mem_span_pair]
          exact ⟨1, 0, by simp⟩)
      have hpx : polar q x w' = b := by
        rw [hxdec, QuadraticMap.polar_add_left, huorth, add_zero, ← hab]
        exact polar_comb_left q hw' hwf a b
      have hb : b = 0 := by rw [← hpx]; exact horth
      refine ⟨a, ?_⟩
      rw [← hab, hb, zero_smul, add_zero]
    have hW0U_facts : ∀ (W0 : Submodule K V),
        (∀ x ∈ W0, q x = 0) → w' ∈ W0 → Module.finrank K W0 = m + 1 →
        Module.finrank K (W0.map projU) = m ∧
          ∀ z ∈ W0.map projU, (q.restrict U) z = 0 := by
      intro W0 hsing hwmem hdim
      have hcomp := hHcomp_of_total W0 hsing hwmem
      have hq_zero : ∀ z ∈ W0.map projU, (q.restrict U) z = 0 := by
        rintro z ⟨x, hx, rfl⟩
        obtain ⟨a, ha⟩ := hcomp x hx
        have hxdec : x = ((e.symm x).1 : V) + ((e.symm x).2 : V) := decomp x
        have huW : ((e.symm x).2 : V) ∈ W0 := by
          have hsub : ((e.symm x).2 : V) = x - ((e.symm x).1 : V) := by
            rw [eq_sub_iff_add_eq, add_comm]
            exact hxdec.symm
          rw [hsub, ha]
          exact W0.sub_mem hx (W0.smul_mem a hwmem)
        have hq : q ((e.symm x).2 : V) = 0 := hsing _ huW
        change q ((projU x : U) : V) = 0
        rw [projU_apply]
        exact hq
      have hfin : Module.finrank K (W0.map projU) = m := by
        let f : W0 →ₗ[K] U := projU.comp W0.subtype
        have hrange : f.range = W0.map projU := by
          ext z
          constructor
          · rintro ⟨x, rfl⟩
            exact ⟨x.val, x.property, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨⟨x, hx⟩, rfl⟩
        let kerEquiv : LinearMap.ker f ≃ₗ[K] ↥(W0 ⊓ H) :=
          { toFun := fun z => ⟨z.val.val, z.val.property, by
              apply mem_H_of_projU_eq_zero
              exact z.property⟩
            invFun := fun z => ⟨⟨z.val, z.property.1⟩, by
              change projU z.val = 0
              exact projU_zero_of_mem_H z.val z.property.2⟩
            map_add' := fun a b => rfl
            map_smul' := fun c a => rfl
            left_inv := fun a => rfl
            right_inv := fun a => rfl }
        have hinf : W0 ⊓ H = Submodule.span K {w'} := by
          ext z
          constructor
          · intro hz
            rw [Submodule.mem_inf] at hz
            obtain ⟨hzW, hzH⟩ := hz
            obtain ⟨a, ha⟩ := hcomp z hzW
            have hproj0 := projU_zero_of_mem_H z hzH
            have hu0 : ((e.symm z).2 : V) = 0 := by
              have := congrArg (fun tt : U => (tt : V)) hproj0
              simpa [projU] using this
            have hz_eq : z = a • w' := by
              rw [decomp z, ha, hu0, add_zero]
            rw [Submodule.mem_span_singleton]
            exact ⟨a, hz_eq.symm⟩
          · intro hz
            rw [Submodule.mem_span_singleton] at hz
            obtain ⟨a, rfl⟩ := hz
            constructor
            · exact W0.smul_mem a hwmem
            · have hw'H : w' ∈ H := by
                dsimp only [H]
                exact Submodule.subset_span (by simp)
              exact H.smul_mem a hw'H
        have hkerfin : Module.finrank K (LinearMap.ker f) = 1 := by
          rw [LinearEquiv.finrank_eq kerEquiv, hinf]
          exact finrank_span_singleton hw'0'
        have hrk := LinearMap.finrank_range_add_finrank_ker f
        rw [hrange, hkerfin, hdim] at hrk
        change Module.finrank K (W0.map projU) = m
        omega
      exact ⟨hfin, hq_zero⟩
    have hW1facts := hW0U_facts W1 hW1sing hw'W1 hW1dim
    have hW'facts := hW0U_facts W' hW' hw'w1 hW'd
    haveI : Finite U := inferInstance
    obtain ⟨k, hk_map⟩ := ih (V := U) (q.restrict U) hndU hUfin
      (W1.map projU) (W'.map projU) hW1facts.2 hW'facts.2 hW1facts.1 hW'facts.1
    obtain ⟨G, hGH, hGU, hGq⟩ := lift_restrict_orth q hnd H hUcompl' k
    have hGU' : ∀ u : U, ((G : V ≃ₗ[K] V) : V →ₗ[K] V) (u : V) =
        ((k : U ≃ₗ[K] U) u : V) := by
      intro u
      simpa using hGU u
    have hGH' : ∀ h : H, ((G : V ≃ₗ[K] V) : V →ₗ[K] V) (h : V) = (h : V) := hGH
    have hle : W1.map ((G : V ≃ₗ[K] V) : V →ₗ[K] V) ≤ W' := by
      rintro y ⟨x, hxW1, rfl⟩
      let z := e.symm x
      have hxdec : x = (z.1 : V) + (z.2 : V) := decomp x
      obtain ⟨a, ha⟩ := hHcomp_of_total W1 hW1sing hw'W1 x hxW1
      have hhW' : ((z.1 : H) : V) ∈ W' := by
        have ha' : ((z.1 : H) : V) = a • w' := ha
        rw [ha']
        exact W'.smul_mem a hw'w1
      have hu1 : (z.2 : U) ∈ W1.map projU := by
        refine ⟨x, hxW1, ?_⟩
        apply Subtype.ext
        rfl
      have hku_mem : ((k : U ≃ₗ[K] U) (z.2 : U) : U) ∈ W'.map projU := by
        rw [← hk_map]
        exact ⟨(z.2 : U), hu1, rfl⟩
      obtain ⟨x', hx'W', hx'eq⟩ := Submodule.mem_map.mp hku_mem
      have hu'W' : ((projU x' : U) : V) ∈ W' := by
        obtain ⟨a', ha'⟩ := hHcomp_of_total W' hW' hw'w1 x' hx'W'
        have hdec' := decomp x'
        have hval : ((projU x' : U) : V) = x' - ((e.symm x').1 : V) := by
          change ((e.symm x').2 : V) = x' - ((e.symm x').1 : V)
          rw [eq_sub_iff_add_eq, add_comm]
          exact hdec'.symm
        rw [hval, ha']
        exact W'.sub_mem hx'W' (W'.smul_mem a' hw'w1)
      have hkuW' : ((k : U ≃ₗ[K] U) (z.2 : U) : V) ∈ W' := by
        rw [← congrArg Subtype.val hx'eq]
        exact hu'W'
      have hGx : ((G : V ≃ₗ[K] V) : V →ₗ[K] V) x =
          (z.1 : V) + ((k : U ≃ₗ[K] U) (z.2 : U) : V) := by
        rw [hxdec, map_add, hGH' z.1, hGU' z.2]
      rw [hGx]
      exact W'.add_mem hhW' hkuW'
    have hfin_eq : Module.finrank K (W1.map ((G : V ≃ₗ[K] V) : V →ₗ[K] V)) =
        Module.finrank K W' := by
      rw [LinearEquiv.finrank_map_eq (G.val : V ≃ₗ[K] V) W1, hW1dim, hW'd]
    have hWeq : W1.map ((G : V ≃ₗ[K] V) : V →ₗ[K] V) = W' :=
      Submodule.eq_of_le_of_finrank_eq hle hfin_eq
    refine ⟨G * g0, ?_⟩
    have hcomp : (((G * g0 : orth q) : V ≃ₗ[K] V) : V →ₗ[K] V) =
        ((G : V ≃ₗ[K] V) : V →ₗ[K] V).comp ((g0 : V ≃ₗ[K] V) : V →ₗ[K] V) := by
      ext x
      exact act_mul q G g0 x
    rw [hcomp, Submodule.map_comp]
    exact hWeq

#print axioms regular_of_nondeg
#print axioms hyper_pair_exists
#print axioms nondeg_restrict_perp_of_isCompl
#print axioms lift_restrict_orth
#print axioms orth_transitive_max_total_singular
end
end HS.AlmostSimple.Quadratic
