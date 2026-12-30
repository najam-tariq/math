import Witness.LanfordFirstNewGapFromBulk
import Witness.LanfordWideShellComplete

namespace FeigenbaumTangency
open Set Filter Function
open LanfordGrid
open scoped Topology
noncomputable section

/-- The independently checked wide midpoint replay can be reused
in any joint physical exclusion cover. -/
theorem lanford_bulk_midpoint_band : LanfordBulkBand ((218:ℝ)/1000) ((222:ℝ)/1000) := by
  intro z hz
  refine ⟨_,_,_,_,_,_,LanfordGrid.WideShell.wider_shell_replay,?_⟩
  convert hz using 1; norm_num

/-- For a checked contiguous bulk band reaching the widened upper
strip, its physical exclusion and the unique negative centers with
square-root gaps are realized in the same shape. -/
theorem LanfordBulkBand.physical_unique_with_band {a b : ℝ} (h : LanfordBulkBand a b)
    (h₀ : 0<a) (h₂ : (2057:ℝ)/5000≤b) (hHi : b≤lanfordDepth32High) :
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
              (∀ s∈(Icc l ((8923:ℝ)/100000) ∪ (Icc ((218:ℝ)/1000) ((222:ℝ)/1000) ∪ Icc a ((413:ℝ)/1000))),
                ¬IsPeriodicPt (fun x => P n s*f x) (2^(n+34)) critical) ∧
              (∀ s∈lanfordExtendedCrossing,
                IsPeriodicPt (fun x => P n s*f x) (2^(n+34)) critical ↔
                IsPeriodicPt (fun x => P n s*f x) (2^(n+33)) critical) := by
  have hPos : Icc a b⊆Ioc (0:ℝ) lanfordDepth32High :=
    fun _ hs => ⟨h₀.trans_le hs.1,hs.2.trans hHi⟩
  let I := Icc ((218:ℝ)/1000) ((222:ℝ)/1000) ∪ Icc a b
  have hI : IsCompact I := isCompact_Icc.union isCompact_Icc
  have hIpos : I⊆Ioc (0:ℝ) lanfordDepth32High :=
    union_subset (fun _ hs => ⟨(by norm_num : (0:ℝ)<218/1000).trans_le hs.1,
      hs.2.trans (by norm_num [lanfordDepth32High])⟩) hPos
  obtain ⟨lam,A,l,hLo,hUp,hl,hA,hP⟩ :=
    exists_lanford_physical_joined_negative_profile hI hIpos (fun z hz =>
      hz.elim (lanford_bulk_midpoint_band z) (h z))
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
  · exact Or.inl hs
  · exact Or.inr (Or.inl (Or.inl hs))
  · by_cases hz : s≤(2057:ℝ)/5000
    · exact Or.inr (Or.inl (Or.inr ⟨hs.1,hz.trans h₂⟩))
    · exact Or.inr (Or.inr ⟨(lt_of_not_ge hz).le,hs.2⟩)

#print axioms lanford_bulk_midpoint_band
#print axioms LanfordBulkBand.physical_unique_with_band

end
end FeigenbaumTangency
