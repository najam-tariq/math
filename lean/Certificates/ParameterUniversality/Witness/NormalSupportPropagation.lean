import Witness.RegularOrbitWindows

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- Support tested by compactly supported smooth real fields.
This definition only describes where the functional detects
local variations; it does not postulate hybrid geometry. -/
def normalTestSupport (ell : (ℝ→ℝ)→ₗ[ℝ] ℝ) : Set ℝ :=
  {x | ∀ U : Set ℝ, IsOpen U → x∈U →
    ∃ t : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder t ∧ IsCompact (tsupport t) ∧
      tsupport t⊆U ∧ ell t≠0}

theorem normalTestSupport_isClosed (ell : (ℝ→ℝ)→ₗ[ℝ] ℝ) :
    IsClosed (normalTestSupport ell) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ¬(∀ U : Set ℝ, IsOpen U → x∈U → ∃ t : ℝ→ℝ,
    ContDiff ℝ shapeSmoothOrder t ∧ IsCompact (tsupport t) ∧ tsupport t⊆U ∧ ell t≠0) at hx
  push Not at hx
  obtain ⟨U,hU,hxU,hZero⟩ := hx
  refine Filter.mem_of_superset (hU.mem_nhds hxU) ?_
  intro y hy hys
  obtain ⟨t,ht,hK,hs,he⟩ := hys U hU hy
  exact he (hZero t ht hK hs)

/-- A closed nonempty set propagated through every regular
point of a minimal two-sided orbit fills the space. The one
exceptional point is handled by the opposite half orbit,
which cannot hit it again by aperiodicity. -/
theorem closed_support_of_regular_half_orbit
    {X : Type*} [TopologicalSpace X] (T : X≃X) (bad : X) {S : Set X}
    (hClosed : IsClosed S) (hNe : S.Nonempty)
    (hAperiodic : ∀ n>0, ((⇑T)^[n]) bad≠bad)
    (hF : ∀ x, DenseRange (fun n : ℕ => ((⇑T)^[n]) x))
    (hB : ∀ x, DenseRange (fun n : ℕ => ((⇑T.symm)^[n]) x))
    (hStep : ∀ x≠bad, x∈S ↔ T x∈S) : S=univ := by
  obtain ⟨x,hx⟩ := hNe
  by_cases hNo : ∀ n : ℕ, ((⇑T)^[n]) x≠bad
  · have hIn (n : ℕ) : ((⇑T)^[n]) x∈S := by
      induction n with
      | zero => exact hx
      | succ n ih =>
        rw [iterate_succ_apply']
        exact (hStep _ (hNo n)).mp ih
    exact eq_univ_of_forall (fun y => closure_minimal (by rintro _ ⟨n,rfl⟩; exact hIn n)
      hClosed (hF x y))
  · push Not at hNo
    obtain ⟨n,hn⟩ := hNo
    have hAvoid (i : ℕ) : ((⇑T.symm)^[i+1]) x≠bad := by
      intro hh
      have hLeft : LeftInverse (⇑T) (⇑T.symm) := T.apply_symm_apply
      have he : ((⇑T)^[i+1]) bad=x := by rw [←hh]; exact (hLeft.iterate (i+1)) x
      apply hAperiodic (n+(i+1)) (by omega)
      rw [iterate_add_apply,he,hn]
    have hIn (i : ℕ) : ((⇑T.symm)^[i]) x∈S := by
      induction i with
      | zero => exact hx
      | succ i ih =>
        apply (hStep _ (hAvoid i)).mpr
        rw [iterate_succ_apply',T.apply_symm_apply]
        exact ih
    exact eq_univ_of_forall (fun y => closure_minimal (by rintro _ ⟨n,rfl⟩; exact hIn n)
      hClosed (hB x y))

/-- Once localized conjugacy transports detection through every
regular point of the Cantor set, the half-orbit argument verifies
that all phases of that set detect local variations. -/
theorem normalTestSupport_eq_of_cantor_transport
    (ell : (ℝ→ℝ)→ₗ[ℝ] ℝ) {K : Set ℝ} (T : K≃K) (bad : K)
    (hSub : normalTestSupport ell⊆K) (hNe : (normalTestSupport ell).Nonempty)
    (hAperiodic : ∀ n>0, ((⇑T)^[n]) bad≠bad)
    (hF : ∀ x, DenseRange (fun n : ℕ => ((⇑T)^[n]) x))
    (hB : ∀ x, DenseRange (fun n : ℕ => ((⇑T.symm)^[n]) x))
    (hTransfer : ∀ x≠bad, (x:ℝ)∈normalTestSupport ell ↔ (T x:ℝ)∈normalTestSupport ell) :
    normalTestSupport ell=K := by
  let S : Set K := Subtype.val ⁻¹' normalTestSupport ell
  have hClosed : IsClosed S := (normalTestSupport_isClosed ell).preimage continuous_subtype_val
  have hNe' : S.Nonempty := by
    obtain ⟨x,hx⟩ := hNe
    exact ⟨⟨x,hSub hx⟩,hx⟩
  have h := closed_support_of_regular_half_orbit T bad hClosed hNe' hAperiodic hF hB hTransfer
  apply subset_antisymm hSub
  intro x hx
  have hh : (⟨x,hx⟩:K)∈S := h.symm ▸ mem_univ _
  exact hh

#print axioms normalTestSupport_isClosed
#print axioms closed_support_of_regular_half_orbit
#print axioms normalTestSupport_eq_of_cantor_transport

end
end FeigenbaumTangency
