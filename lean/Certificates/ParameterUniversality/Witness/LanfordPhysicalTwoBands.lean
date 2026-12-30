import Witness.LanfordPhysicalUniqueWithBand

namespace FeigenbaumTangency
open Set Filter Function
open LanfordGrid
open scoped Topology
noncomputable section

/-- Exclusion intervals after joining the checked bands to their
respective physical seam and upper edge. -/
def lanfordPhysicalTwoBandExclusion (l v a : ℝ) : Set ℝ :=
  Icc l v ∪ (Icc ((218:ℝ)/1000) ((222:ℝ)/1000) ∪ Icc a ((413:ℝ)/1000))

/-- The extra lower band overlaps the analytical seam, and the extra
upper band overlaps the analytical upper strip. Both, the old midpoint,
and the unique bracketed centers hold in the same physical shape. -/
theorem lanford_physical_unique_with_two_reference_bands {u v a b : ℝ}
    (low : LanfordShellReference (Icc u v)) (upper : LanfordShellReference (Icc a b))
    (hu : 0 < u) (hLower : u≤(8923:ℝ)/100000) (hv : v≤lanfordDepth32High)
    (ha : 0 < a) (hUpper : (2057:ℝ)/5000≤b) (hb : b≤lanfordDepth32High) :
    ∃ (lam : ℝ) (A : ℝ→ℝ) (l : ℝ),
      (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      l∈Ioo (0:ℝ) (89/1000) ∧ A l=A lanfordDepth32High*(Real.sqrt lam)⁻¹ ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1,
        ∃ f critical cutoff, AppendixAShape f critical cutoff ∧ deriv (deriv f) critical<0 ∧
          ∃ roots : ℕ→ℝ,
            let P := fun n s => physicalParameter pStar eps (-A s*((Real.sqrt lam)⁻¹)^n)
            let B := fun n => P n (roots n)
            Tendsto B atTop (𝓝 pStar) ∧ Tendsto (gapRatio B) atTop (𝓝 (Real.sqrt lam)) ∧
            ∀ᶠ n : ℕ in atTop,
              roots n∈lanfordTrialBracket ∧ B n∈Ioo (0:ℝ) pStar ∧ B n<B (n+1) ∧
              minimalPeriod (fun x => B n*f x) critical=2^(n+33) ∧
              (∀ s∈lanfordTrialBracket,
                IsPeriodicPt (fun x => P n s*f x) (2^(n+33)) critical ↔ s=roots n) ∧
              (∀ s∈(lanfordPhysicalTwoBandExclusion l v a),
                ¬IsPeriodicPt (fun x => P n s*f x) (2^(n+34)) critical) ∧
              (∀ s∈lanfordExtendedCrossing,
                IsPeriodicPt (fun x => P n s*f x) (2^(n+34)) critical ↔
                IsPeriodicPt (fun x => P n s*f x) (2^(n+33)) critical) := by
  let mid := Icc ((218:ℝ)/1000) ((222:ℝ)/1000)
  let I := Icc u v ∪ (mid ∪ Icc a b)
  have hI : IsCompact I := isCompact_Icc.union (isCompact_Icc.union isCompact_Icc)
  have hLow : Icc u v⊆Ioc (0:ℝ) lanfordDepth32High :=
    fun _ hs => ⟨hu.trans_le hs.1,hs.2.trans hv⟩
  have hMid : mid⊆Ioc (0:ℝ) lanfordDepth32High := fun _ hs =>
    ⟨(by norm_num : (0:ℝ) < 218/1000).trans_le hs.1,
      hs.2.trans (by norm_num [lanfordDepth32High])⟩
  have hHi : Icc a b⊆Ioc (0:ℝ) lanfordDepth32High :=
    fun _ hs => ⟨ha.trans_le hs.1,hs.2.trans hb⟩
  have hIpos : I⊆Ioc (0:ℝ) lanfordDepth32High := union_subset hLow (union_subset hMid hHi)
  obtain ⟨lam,A,l,hLo,hUp,hl,hA,hP⟩ :=
    exists_lanford_physical_joined_negative_profile_of_reference hI hIpos
      (LanfordShellReference.union low (LanfordShellReference.union
        (lanford_shell_reference_of_cover lanford_bulk_midpoint_band) upper))
  refine ⟨lam,A,l,hLo,hUp,hl,hA,?_⟩
  filter_upwards [hP] with eps he
  obtain ⟨_,pStar,hpStar,f,critical,cutoff,hShape,hQuad,roots,hLim,hGap,hLate⟩ := he
  refine ⟨pStar,hpStar,f,critical,cutoff,hShape,hQuad,roots,hLim,hGap,?_⟩
  filter_upwards [hLate] with n hn
  obtain ⟨hBr,hB,hOrd,hPer,hUnique,hEx,hInh,_⟩ := hn
  refine ⟨hBr,hB,hOrd,hPer,hUnique,?_,hInh⟩
  intro s hs
  apply hEx s
  rcases hs with hs | hs | hs
  · by_cases hz : s≤(8923:ℝ)/100000
    · exact Or.inl ⟨hs.1,hz⟩
    · exact Or.inr (Or.inl (Or.inl ⟨hLower.trans (lt_of_not_ge hz).le,hs.2⟩))
  · exact Or.inr (Or.inl (Or.inr (Or.inl hs)))
  · by_cases hz : s≤(2057:ℝ)/5000
    · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨hs.1,hz.trans hUpper⟩)))
    · exact Or.inr (Or.inr ⟨(lt_of_not_ge hz).le,hs.2⟩)

theorem LanfordBulkBand.physical_unique_with_two_bands {u v a b : ℝ}
    (low : LanfordBulkBand u v) (upper : LanfordBulkBand a b)
    (hu : 0 < u) (hLower : u≤(8923:ℝ)/100000) (hv : v≤lanfordDepth32High)
    (ha : 0 < a) (hUpper : (2057:ℝ)/5000≤b) (hb : b≤lanfordDepth32High) :
    ∃ (lam : ℝ) (A : ℝ→ℝ) (l : ℝ),
      (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      l∈Ioo (0:ℝ) (89/1000) ∧ A l=A lanfordDepth32High*(Real.sqrt lam)⁻¹ ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1,
        ∃ f critical cutoff, AppendixAShape f critical cutoff ∧ deriv (deriv f) critical<0 ∧
          ∃ roots : ℕ→ℝ,
            let P := fun n s => physicalParameter pStar eps (-A s*((Real.sqrt lam)⁻¹)^n)
            let B := fun n => P n (roots n)
            Tendsto B atTop (𝓝 pStar) ∧ Tendsto (gapRatio B) atTop (𝓝 (Real.sqrt lam)) ∧
            ∀ᶠ n : ℕ in atTop,
              roots n∈lanfordTrialBracket ∧ B n∈Ioo (0:ℝ) pStar ∧ B n<B (n+1) ∧
              minimalPeriod (fun x => B n*f x) critical=2^(n+33) ∧
              (∀ s∈lanfordTrialBracket,
                IsPeriodicPt (fun x => P n s*f x) (2^(n+33)) critical ↔ s=roots n) ∧
              (∀ s∈(lanfordPhysicalTwoBandExclusion l v a),
                ¬IsPeriodicPt (fun x => P n s*f x) (2^(n+34)) critical) ∧
              (∀ s∈lanfordExtendedCrossing,
                IsPeriodicPt (fun x => P n s*f x) (2^(n+34)) critical ↔
                IsPeriodicPt (fun x => P n s*f x) (2^(n+33)) critical) :=
  lanford_physical_unique_with_two_reference_bands
    (lanford_shell_reference_of_cover low) (lanford_shell_reference_of_cover upper)
    hu hLower hv ha hUpper hb

#print axioms lanford_physical_unique_with_two_reference_bands
#print axioms LanfordBulkBand.physical_unique_with_two_bands

end
end FeigenbaumTangency
