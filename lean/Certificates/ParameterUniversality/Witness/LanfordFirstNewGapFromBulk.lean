import Witness.LanfordBulkBand
import Witness.LanfordPhysicalJoinedNegativeProfile
import Witness.AppendixASuperstableCenter

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

private theorem gapRatio_shift (B : ℕ→ℝ) (N n : ℕ) :
    gapRatio (fun k => B (k+N)) n=gapRatio B (n+N) := by
  simp only [gapRatio,gap]
  rw [Nat.add_right_comm n 1 N,Nat.add_right_comm (n+1) 1 N,Nat.add_right_comm n 1 N]

/-- The remaining complete bulk certificate is sufficient for the actual
Appendix A least-new sequence, starting at a single exact finite seed.
The convergence law concerns these first-new multipliers. -/
theorem exists_lanford_physical_first_new_gap_of_reference
    (h : LanfordShellReference (Icc ((8923:ℝ)/100000) ((2057:ℝ)/5000))) :
    ∃ lam : ℝ, (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      Real.sqrt lam≠lam ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), 0<eps ∧ ∃ pStar∈Ioo (0:ℝ) 1,
        ∃ f critical cutoff, AppendixAShape f critical cutoff ∧ deriv (deriv f) critical<0 ∧
          ∃ (N : ℕ) (B : ℕ→ℝ), StrictMono B ∧ Tendsto B atTop (𝓝 pStar) ∧
            Tendsto (gapRatio B) atTop (𝓝 (Real.sqrt lam)) ∧
            ∀ n, B n∈Ioo (0:ℝ) pStar ∧
              minimalPeriod (fun x => B n*f x) critical=2^(N+n+33) ∧
              firstNewAfter (fun p x => p*f x) critical (2^(N+n+34)) (B n) (B (n+1)) ∧
              ∃ δ>0, ∀ p∈Metric.ball (B n) δ, ∃ x : ℝ,
                minimalPeriod (fun y => p*f y) x=2^(N+n+33) ∧
                |deriv ((fun y => p*f y)^[2^(N+n+33)]) x|<1 := by
  let I := Icc ((8923:ℝ)/100000) ((2057:ℝ)/5000)
  have hPos : I⊆Ioc (0:ℝ) lanfordDepth32High := fun _ hs =>
    ⟨(by norm_num : (0:ℝ)<8923/100000).trans_le hs.1,
      hs.2.trans (by norm_num [lanfordDepth32High])⟩
  obtain ⟨lam,A,l,hLo,hHi,_,_,hProfile⟩ :=
    exists_lanford_physical_joined_negative_profile_of_reference (I:=I) isCompact_Icc hPos h
  have hLam : 1<lam := by linarith only [hLo]
  have hRoot : Real.sqrt lam≠lam := by
    intro he
    have hh := Real.sq_sqrt (show 0≤lam by linarith only [hLam])
    rw [he] at hh
    have hp := mul_pos (show 0<lam by linarith only [hLam]) (sub_pos.mpr hLam)
    nlinarith only [hh,hp]
  refine ⟨lam,hLo,hHi,hRoot,?_⟩
  filter_upwards [hProfile] with eps he
  obtain ⟨heps,pStar,hpStar,f,critical,cutoff,hShape,hQuad,s,hT,hGap,hEvery⟩ := he
  let B := fun n : ℕ => physicalParameter pStar eps (-A (s n)*((Real.sqrt lam)⁻¹)^n)
  have hLate : ∀ᶠ n in atTop, B n∈Ioo (0:ℝ) pStar ∧ B n<B (n+1) ∧
      minimalPeriod (fun x => B n*f x) critical=2^(n+33) ∧
      firstNewAfter (fun p x => p*f x) critical (2^(n+34)) (B n) (B (n+1)) := by
    filter_upwards [hEvery] with n hn
    obtain ⟨_,hB,hOrd,hPer,_,_,_,hFirst⟩ := hn
    exact ⟨hB,hOrd,hPer,hFirst Subset.rfl⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hLate
  let C := fun n : ℕ => B (n+N)
  have hCN (n : ℕ) := hN (n+N) (Nat.le_add_left N n)
  have hMono : StrictMono C := strictMono_nat_of_lt_succ (fun n => by
    simpa only [C,Nat.add_right_comm n 1 N] using (hCN n).2.1)
  have hC : Tendsto C atTop (𝓝 pStar) := hT.comp (tendsto_add_atTop_nat N)
  have hGapC : Tendsto (gapRatio C) atTop (𝓝 (Real.sqrt lam)) := by
    apply (hGap.comp (tendsto_add_atTop_nat N)).congr
    intro n
    exact (gapRatio_shift B N n).symm
  refine ⟨heps,pStar,hpStar,f,critical,cutoff,hShape,hQuad,N,C,hMono,hC,hGapC,?_⟩
  intro n
  have hn := hCN n
  have hPer : minimalPeriod (fun x => C n*f x) critical=2^(N+n+33) := by
    simpa only [C,Nat.add_comm n N] using hn.2.2.1
  refine ⟨hn.1,hPer,?_,hShape.attracting_window_of_center (by positivity) hPer⟩
  simpa only [C,Nat.add_right_comm n 1 N,Nat.add_comm n N] using hn.2.2.2

theorem exists_lanford_physical_first_new_gap_of_bulk
    (h : LanfordBulkBand ((8923:ℝ)/100000) ((2057:ℝ)/5000)) :
    ∃ lam : ℝ, (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      Real.sqrt lam≠lam ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), 0<eps ∧ ∃ pStar∈Ioo (0:ℝ) 1,
        ∃ f critical cutoff, AppendixAShape f critical cutoff ∧ deriv (deriv f) critical<0 ∧
          ∃ (N : ℕ) (B : ℕ→ℝ), StrictMono B ∧ Tendsto B atTop (𝓝 pStar) ∧
            Tendsto (gapRatio B) atTop (𝓝 (Real.sqrt lam)) ∧
            ∀ n, B n∈Ioo (0:ℝ) pStar ∧
              minimalPeriod (fun x => B n*f x) critical=2^(N+n+33) ∧
              firstNewAfter (fun p x => p*f x) critical (2^(N+n+34)) (B n) (B (n+1)) ∧
              ∃ δ>0, ∀ p∈Metric.ball (B n) δ, ∃ x : ℝ,
                minimalPeriod (fun y => p*f y) x=2^(N+n+33) ∧
                |deriv ((fun y => p*f y)^[2^(N+n+33)]) x|<1 :=
  exists_lanford_physical_first_new_gap_of_reference (lanford_shell_reference_of_cover h)

/-- The complete-cover target in the original fixed-seed notation.
The gap quotient is expressed directly in the physical multiplier. -/
theorem exists_lanford_seeded_multiplier_ratio_of_reference
    (h : LanfordShellReference (Icc ((8923:ℝ)/100000) ((2057:ℝ)/5000))) :
    ∃ lam : ℝ, (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      Real.sqrt lam≠lam ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), 0<eps ∧ ∃ pStar∈Ioo (0:ℝ) 1,
        ∃ f critical cutoff, AppendixAShape f critical cutoff ∧ deriv (deriv f) critical<0 ∧
          ∃ (r : ℕ) (B : ℕ→ℝ), 0<r ∧ StrictMono B ∧ Tendsto B atTop (𝓝 pStar) ∧
            Tendsto (fun n : ℕ => (B (n+1)-B n)/(B (n+2)-B (n+1))) atTop (𝓝 (Real.sqrt lam)) ∧
            ∀ n, B n∈Ioo (0:ℝ) pStar ∧
              minimalPeriod (fun x => B n*f x) critical=r*2^n ∧
              firstNewAfter (fun p x => p*f x) critical (r*2^(n+1)) (B n) (B (n+1)) ∧
              ∃ δ>0, ∀ p∈Metric.ball (B n) δ, ∃ x : ℝ,
                minimalPeriod (fun y => p*f y) x=r*2^n ∧
                |deriv ((fun y => p*f y)^[r*2^n]) x|<1 := by
  obtain ⟨lam,hLo,hHi,hDiff,hP⟩ := exists_lanford_physical_first_new_gap_of_reference h
  refine ⟨lam,hLo,hHi,hDiff,?_⟩
  filter_upwards [hP] with eps he
  obtain ⟨heps,pStar,hpStar,f,critical,cutoff,hShape,hQuad,N,B,hMono,hT,hGap,hB⟩ := he
  let r := (2:ℕ)^(N+33)
  have hr : 0<r := by dsimp only [r]; positivity
  have hExp (n : ℕ) : r*2^n=2^(N+n+33) := by
    dsimp only [r]
    rw [←pow_add,show N+33+n=N+n+33 by omega]
  refine ⟨heps,pStar,hpStar,f,critical,cutoff,hShape,hQuad,r,B,hr,hMono,hT,?_,?_⟩
  · simpa only [gapRatio,gap,show ∀ n : ℕ, n+1+1=n+2 by omega] using hGap
  · intro n
    rw [hExp n,hExp (n+1),show N+(n+1)+33=N+n+34 by omega]
    exact hB n

theorem exists_lanford_seeded_multiplier_ratio_of_bulk
    (h : LanfordBulkBand ((8923:ℝ)/100000) ((2057:ℝ)/5000)) :
    ∃ lam : ℝ, (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      Real.sqrt lam≠lam ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), 0<eps ∧ ∃ pStar∈Ioo (0:ℝ) 1,
        ∃ f critical cutoff, AppendixAShape f critical cutoff ∧ deriv (deriv f) critical<0 ∧
          ∃ (r : ℕ) (B : ℕ→ℝ), 0<r ∧ StrictMono B ∧ Tendsto B atTop (𝓝 pStar) ∧
            Tendsto (fun n : ℕ => (B (n+1)-B n)/(B (n+2)-B (n+1))) atTop (𝓝 (Real.sqrt lam)) ∧
            ∀ n, B n∈Ioo (0:ℝ) pStar ∧
              minimalPeriod (fun x => B n*f x) critical=r*2^n ∧
              firstNewAfter (fun p x => p*f x) critical (r*2^(n+1)) (B n) (B (n+1)) ∧
              ∃ δ>0, ∀ p∈Metric.ball (B n) δ, ∃ x : ℝ,
                minimalPeriod (fun y => p*f y) x=r*2^n ∧
                |deriv ((fun y => p*f y)^[r*2^n]) x|<1 :=
  exists_lanford_seeded_multiplier_ratio_of_reference (lanford_shell_reference_of_cover h)

#print axioms exists_lanford_physical_first_new_gap_of_reference
#print axioms exists_lanford_seeded_multiplier_ratio_of_reference
#print axioms exists_lanford_seeded_multiplier_ratio_of_bulk
#print axioms exists_lanford_physical_first_new_gap_of_bulk

end
end FeigenbaumTangency
