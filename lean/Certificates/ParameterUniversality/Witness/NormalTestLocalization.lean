import Witness.NormalPostcomposition
import Mathlib.Geometry.Manifold.PartitionOfUnity

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology Manifold BigOperators
noncomputable section

/-- If a compact test detects a linear functional, its closed
support meets the support of the functional. The proof takes a
finite part of a smooth partition of unity on the compact support.
No continuity of the functional is needed for that finite sum. -/
theorem compact_test_detects_support
    (ell : (ℝ → ℝ) →ₗ[ℝ] ℝ) {t : ℝ → ℝ} (ht : ContDiff ℝ shapeSmoothOrder t)
    (hK : IsCompact (tsupport t)) (hDetect : ell t ≠ 0) :
    (tsupport t ∩ normalTestSupport ell).Nonempty := by
  classical
  let K := tsupport t
  by_contra! hEmpty
  have hAvoid : ∀ x : K, (x:ℝ) ∉ normalTestSupport ell := by
    intro x hx
    have hh : (x:ℝ) ∈ tsupport t ∩ normalTestSupport ell := ⟨x.property,hx⟩
    rwa [hEmpty] at hh
  have hCover (x : K) : ∃ O : Set ℝ, IsOpen O ∧ (x:ℝ)∈O ∧
      ∀ v : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder v → IsCompact (tsupport v) →
        tsupport v⊆O → ell v=0 := by
    have hx := hAvoid x
    change ¬(∀ O : Set ℝ, IsOpen O → (x:ℝ)∈O →
        ∃ v : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder v ∧ IsCompact (tsupport v) ∧
          tsupport v⊆O ∧ ell v≠0) at hx
    push Not at hx
    exact hx
  choose O hOpen hMem hZero using hCover
  have hKO : K ⊆ ⋃ i, O i := by
    intro x hx
    exact mem_iUnion_of_mem ⟨x,hx⟩ (hMem ⟨x,hx⟩)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ,ℝ)) (isClosed_tsupport t) O hOpen hKO
  have hFinite := ρ.locallyFinite.finite_nonempty_inter_compact hK
  let S := hFinite.toFinset
  have hOne (x : ℝ) (hx : x ∈ K) : ∑ i ∈ S, ρ i x = 1 := by
    rw [← ρ.sum_eq_one hx, finsum_eq_sum_of_support_subset]
    intro i hi
    change i ∈ hFinite.toFinset
    rw [Set.Finite.mem_toFinset]
    exact ⟨x,⟨hi,hx⟩⟩
  let tᵢ (i : K) := fun x => ρ i x * t x
  have hSum : t = ∑ i ∈ S, tᵢ i := by
    funext x
    rw [Finset.sum_apply]
    change t x = ∑ i ∈ S, ρ i x * t x
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ K
    · rw [hOne x hx,one_mul]
    · have he : t x = 0 := notMem_support.mp fun hx' => hx (subset_tsupport t hx')
      simp [he]
  have hVan (i : K) : ell (tᵢ i) = 0 := by
    have hS : ContDiff ℝ shapeSmoothOrder (fun x => ρ i x) :=
      contMDiff_iff_contDiff.mp (ρ i).contMDiff
    have hComp : IsCompact (tsupport (tᵢ i)) :=
      hK.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right
    exact hZero i _ (hS.mul ht) hComp (tsupport_mul_subset_left.trans (hρ i))
  apply hDetect
  rw [hSum,map_sum]
  simp only [hVan,Finset.sum_const_zero]

/-- Dependence on a compact interval permits a compact
cutoff of any detecting smooth field. -/
theorem normalTestSupport_nonempty_of_local_detection
    (ell : (ℝ → ℝ) →ₗ[ℝ] ℝ) {lo hi : ℝ} (hI : lo ≤ hi)
    (hLocal : ∀ f g : ℝ → ℝ, EqOn f g (Icc lo hi) → ell f = ell g)
    {k : ℝ → ℝ} (hk : ContDiff ℝ shapeSmoothOrder k) (hK : ell k ≠ 0) :
    (normalTestSupport ell).Nonempty := by
  have hSub : Icc lo hi ⊆ Ioo (lo-1) (hi+1) := by
    intro x hx
    exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  obtain ⟨ρ,hρ,hComp,_,_,hOne⟩ :=
    exists_interval_plateau isCompact_Icc ⟨lo,⟨le_rfl,hI⟩⟩ hSub
  let t := fun x => ρ x * k x
  have ht : EqOn t k (Icc lo hi) := by
    intro x hx
    change ρ x * k x = k x
    rw [show ρ x = 1 from hOne hx,one_mul]
  have he : ell t ≠ 0 := by rwa [hLocal _ _ ht]
  exact (compact_test_detects_support ell (hρ.mul hk)
    (hComp.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left) he).mono inter_subset_right

/-- A functional that depends only on the physical interval
can detect no local test outside that interval. -/
theorem normalTestSupport_subset_of_interval_locality
    (ell : (ℝ → ℝ) →ₗ[ℝ] ℝ) {lo hi : ℝ}
    (hLocal : ∀ f g : ℝ → ℝ, EqOn f g (Icc lo hi) → ell f = ell g) :
    normalTestSupport ell ⊆ Icc lo hi := by
  intro x hx
  by_contra hx'
  obtain ⟨t,_,_,hT,hD⟩ := hx (Icc lo hi)ᶜ isClosed_Icc.isOpen_compl hx'
  have he : EqOn t 0 (Icc lo hi) := by
    intro y hy
    exact notMem_support.mp (fun hy' => (hT (subset_tsupport t hy')) hy)
  exact hD ((hLocal _ _ he).trans (map_zero ell))

/-- Smooth fields agreeing on an open neighborhood of the
test support have the same pairing. Compact cutoffs make
the statement valid for all smooth fields on the line. -/
theorem normal_eq_of_eq_near_testSupport
    (ell : (ℝ → ℝ) →ₗ[ℝ] ℝ) {lo hi : ℝ} (hI : lo ≤ hi)
    (hLocal : ∀ f g : ℝ → ℝ, EqOn f g (Icc lo hi) → ell f = ell g)
    {O : Set ℝ} (hOpen : IsOpen O) (hSub : normalTestSupport ell ⊆ O)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (hEq : EqOn f g O) :
    ell f = ell g := by
  have hRoom : Icc lo hi ⊆ Ioo (lo-1) (hi+1) := by
    intro x hx
    exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  obtain ⟨ρ,hρ,hComp,_,_,hOne⟩ :=
    exists_interval_plateau isCompact_Icc ⟨lo,⟨le_rfl,hI⟩⟩ hRoom
  let t := fun x => ρ x * (f x-g x)
  have hOn : EqOn t (f-g) (Icc lo hi) := by
    intro x hx
    change ρ x * (f x-g x) = f x-g x
    rw [show ρ x=1 from hOne hx,one_mul]
  have hT : tsupport t ⊆ Oᶜ := by
    apply closure_minimal _ hOpen.isClosed_compl
    intro x hx
    change x∉O
    intro hxO
    exact hx (by simp [t,hEq hxO] : t x = 0)
  apply sub_eq_zero.mp
  rw [←map_sub,←hLocal _ _ hOn]
  by_contra hD
  obtain ⟨x,hx,hxs⟩ := compact_test_detects_support ell (hρ.mul (hf.sub hg))
    (hComp.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left) hD
  exact hT hx (hSub hxs)

/-- From a bounded map normal that detects a smooth even
variation, construct a postcomposition normal with locality,
finite-order continuity, and nonempty test support. -/
theorem SquarePushforwardChart.postcompositionNormal_data
    {F ψ W U : ℝ → ℝ} {lo hi : ℝ} (C : SquarePushforwardChart F ψ W U lo hi)
    (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hL : JetBoundedNormal L n (Icc (-1) 1) B)
    (hLocal : ∀ f g : ℝ → ℝ, EqOn f g (Icc (-1) 1) → L f = L g)
    {f : ℝ → ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) (hEven : Function.Even f)
    (hDetect : L f ≠ 0) :
    let ell := postcompositionNormal F L
    (∀ f g : ℝ → ℝ, EqOn f g (Icc lo hi) → ell f = ell g) ∧
      (normalTestSupport ell).Nonempty ∧ normalTestSupport ell ⊆ Icc lo hi ∧
      (∃ A ≥ 0, JetBoundedNormal ell n (Icc lo hi) A) := by
  let ell := postcompositionNormal F L
  have hLoc : ∀ f g : ℝ → ℝ, EqOn f g (Icc lo hi) → ell f = ell g := by
    intro f g hEq
    exact hLocal _ _ (fun x hx => hEq (C.old_mapsTo hx))
  obtain ⟨k,hk,_,hkd⟩ := C.detecting_analytic_postcomposition L hB hL hLocal hf hEven hDetect
  exact ⟨hLoc,normalTestSupport_nonempty_of_local_detection ell C.ordered.le hLoc hk hkd,
    normalTestSupport_subset_of_interval_locality ell hLoc,
    postcompositionNormal_jet_bound C.smoothF C.old_mapsTo L hB hL⟩

#print axioms compact_test_detects_support
#print axioms normalTestSupport_nonempty_of_local_detection
#print axioms normalTestSupport_subset_of_interval_locality
#print axioms normal_eq_of_eq_near_testSupport
#print axioms SquarePushforwardChart.postcompositionNormal_data

end
end FeigenbaumTangency
