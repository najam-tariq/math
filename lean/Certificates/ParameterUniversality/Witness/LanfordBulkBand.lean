import Witness.LanfordBulkCellReplay
import Witness.LanfordPhysicalShellEdges

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
open LanfordGrid
noncomputable section

/-- A band is covered by already checked coefficient replays; the
signed family has not yet been chosen. -/
def LanfordBulkBand (a b : ℝ) : Prop :=
  ∀ z∈Icc a b, ∃ (s T : ℝ) (ts : ℕ → ForwardGridTube)
    (vs : ℕ → Row) (e : ℕ → ℝ) (k : ℕ),
    WorkingShellReplay s T ts vs e k ∧ z∈Icc (s-T) (s+T)

theorem LanfordBulkBand.of_cell {B : BulkCell} {k : ℕ}
    (h : WorkingShellReplay B.mid B.width B.tube B.v B.realError k) :
    LanfordBulkBand B.left B.right := by
  intro z hz
  refine ⟨B.mid,B.width,B.tube,B.v,B.realError,k,h,?_⟩
  rwa [B.mid_sub_width,B.mid_add_width]

theorem LanfordBulkBand.of_replay_interval {B : BulkCell} {k : ℕ} {a b : ℝ}
    (h : WorkingShellReplay B.mid B.width B.tube B.v B.realError k)
    (hI : Icc (B.mid-B.width) (B.mid+B.width)=Icc a b) :
    LanfordBulkBand a b := by
  intro s hs
  refine ⟨_,_,_,_,_,_,h,?_⟩
  rwa [hI]

theorem LanfordBulkBand.join {a b c : ℝ}
    (h₁ : LanfordBulkBand a b) (h₂ : LanfordBulkBand b c) : LanfordBulkBand a c := by
  intro s hs
  by_cases h : s ≤ b
  · exact h₁ s ⟨hs.1,h⟩
  · exact h₂ s ⟨(lt_of_not_ge h).le,hs.2⟩

/-- A checked band reaching the widened upper exclusion gives a
continuous raw exclusion up to 0.413 in the same physical family. -/
theorem LanfordBulkBand.physical_join_upper_sharp {a b : ℝ} (h : LanfordBulkBand a b)
    (h₀ : 0 < a) (h₂ : (2057:ℝ)/5000≤b)
    (hHi : b≤lanfordDepth32High) :
    ∃ (lam : ℝ) (A : ℝ → ℝ) (lower : ℝ),
      (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      lower∈Ioo (0:ℝ) (89/1000) ∧
      A lower=A lanfordDepth32High*(Real.sqrt lam)⁻¹ ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 →
          (∀ s∈(Icc lower ((8923:ℝ)/100000) ∪ Icc a ((413:ℝ)/1000)),
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            ¬ IsPeriodicPt k (2^(n+34)) critical) ∧
          ∀ s∈lanfordExtendedCrossing,
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            IsPeriodicPt k (2^(n+34)) critical ↔ IsPeriodicPt k (2^(n+33)) critical := by
  have hPos : Icc a b ⊆ Ioc (0:ℝ) lanfordDepth32High :=
    fun _ hs => ⟨h₀.trans_le hs.1,hs.2.trans hHi⟩
  obtain ⟨lam,A,lower,hLo,hUp,hL,hAmp,hP⟩ :=
    exists_lanford_physical_shell_sharp_edges_with_cover isCompact_Icc hPos h
  refine ⟨lam,A,lower,hLo,hUp,hL,hAmp,?_⟩
  filter_upwards [hP] with eps he
  obtain ⟨pStar,hpStar,f,crit,cut,hShape,hN⟩ := he
  refine ⟨pStar,hpStar,f,crit,cut,hShape,?_⟩
  filter_upwards [hN] with n hn d hd
  refine ⟨fun s hs => (hn d hd).1 s ?_,(hn d hd).2⟩
  rcases hs with hs | hs
  · exact Or.inl hs
  · by_cases hz : s≤(2057:ℝ)/5000
    · exact Or.inr (Or.inl ⟨hs.1,hz.trans h₂⟩)
    · exact Or.inr (Or.inr ⟨(lt_of_not_ge hz).le,hs.2⟩)

/-- A checked band reaching the widened upper exclusion gives a
continuous raw exclusion up to 0.413 in the same physical family. -/
theorem LanfordBulkBand.physical_join_upper {a b : ℝ} (h : LanfordBulkBand a b)
    (h₀ : 0 < a) (h₂ : (2057:ℝ)/5000≤b)
    (hHi : b≤lanfordDepth32High) :
    ∃ (lam : ℝ) (A : ℝ → ℝ) (lower : ℝ),
      (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      lower∈Ioo (0:ℝ) (89/1000) ∧
      A lower=A lanfordDepth32High*(Real.sqrt lam)⁻¹ ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 →
          (∀ s∈(Icc lower ((8904:ℝ)/100000) ∪ Icc a ((413:ℝ)/1000)),
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            ¬ IsPeriodicPt k (2^(n+34)) critical) ∧
          ∀ s∈lanfordExtendedCrossing,
            let k := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            IsPeriodicPt k (2^(n+34)) critical ↔ IsPeriodicPt k (2^(n+33)) critical := by
  obtain ⟨lam,A,lower,hLo,hUp,hL,hAmp,hP⟩ := h.physical_join_upper_sharp h₀ h₂ hHi
  refine ⟨lam,A,lower,hLo,hUp,hL,hAmp,?_⟩
  filter_upwards [hP] with eps he
  obtain ⟨pStar,hp,f,crit,cut,hShape,hN⟩ := he
  refine ⟨pStar,hp,f,crit,cut,hShape,?_⟩
  filter_upwards [hN] with n hn d hd
  refine ⟨fun s hs => (hn d hd).1 s ?_,(hn d hd).2⟩
  rcases hs with hs | hs
  · exact Or.inl ⟨hs.1,hs.2.trans (by norm_num)⟩
  · exact Or.inr hs

#print axioms LanfordBulkBand.of_cell
#print axioms LanfordBulkBand.join
#print axioms LanfordBulkBand.physical_join_upper_sharp
#print axioms LanfordBulkBand.physical_join_upper

end
end FeigenbaumTangency
