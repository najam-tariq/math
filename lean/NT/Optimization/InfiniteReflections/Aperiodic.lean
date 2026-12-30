import NT.Optimization.InfiniteReflections.ConstructedWord

namespace GaoHan

open scoped Matrix.Norms.Elementwise

def EventuallyPeriodic (w : Word) : Prop :=
  ∃ start period : ℕ, 0 < period ∧ ∀ t ≥ start, w (t+period)=w t

/-- Each stage contains an A block of at least twice the stage number.
Every such block omits slot 2, even though slot 2 recurs without bound. -/
theorem chosen_aperiodic (z : ℕ→E) (hz : ∀ n, ‖z n‖=1) :
    ¬EventuallyPeriodic (chosenWord z hz) := by
  rintro ⟨start,period,hpos,hperiod⟩
  let w := chosenWord z hz
  let cs := chosenChunks z hz
  let b := max start period
  let s := stage z hz b
  obtain ⟨n,hn,hc⟩ : ∃ n, b ≤ n ∧ cs n = aChunk s := by
    cases hs : s.swap
    · refine ⟨2*b,by omega,?_⟩
      change chosenChunks z hz (2*b)=aChunk s
      rw [chosen_even]
      simp [firstChunk,s,hs]
    · refine ⟨2*b+1,by omega,?_⟩
      change chosenChunks z hz (2*b+1)=aChunk s
      rw [chosen_odd]
      simp [secondChunk,s,hs]
  let L := offset cs n
  have hb : b ≤ L := hn.trans (offset_least cs n)
  have hstart : start ≤ L := (le_max_left _ _).trans hb
  have hlen : period ≤ chunkLen (cs n) := by
    rw [hc]
    change period ≤ 2*s.k
    have hk := s.k_long
    have hp : period ≤ b := le_max_right _ _
    omega
  have hblock (i : ℕ) (hi : i < period) : w (L+i) ≠ (2:Slot) := by
    change assembledWord cs (offset cs n+i) ≠ (2:Slot)
    rw [assembled_at cs n i (hi.trans_le hlen),hc]
    change alternate 1 i ≠ (2:Slot)
    unfold alternate
    split <;> decide
  have hall (i : ℕ) : w (L+i) ≠ (2:Slot) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < period
      · exact hblock i hi
      · have hp₁ : i - period < i := by omega
        have hp₃ : start ≤ L+(i-period) := by omega
        have he : w (L+i)=w (L+(i-period)) := by
          have he' : L+i=L+(i-period)+period := by omega
          rw [he']
          exact hperiod _ hp₃
        rw [he]
        exact ih _ hp₁
  obtain ⟨m,hm,hwm⟩ := chosen_recurrent z hz (2:Slot) L
  have he : m=L+(m-L) := by omega
  have hh : w (L+(m-L))=(2:Slot) := calc
    _ = w m := congrArg w he.symm
    _ = _ := hwm
  exact hall (m-L) hh

#print axioms chosen_aperiodic

end GaoHan
