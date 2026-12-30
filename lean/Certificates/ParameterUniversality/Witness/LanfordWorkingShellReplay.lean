import Witness.LanfordWorkingTube
import Witness.LanfordMidShellPhysical

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section
open LanfordGrid

/-- Integer grid tubes and affine budgets for a shell cell. The cap
is local to the derivative checks, not the analytic return. -/
structure WorkingShellReplay (s T : ℝ) (tube : ℕ → ForwardGridTube) (v : ℕ → Row)
    (e : ℕ → ℝ) (k : ℕ) : Prop where
  low : 0 < s-T
  high : s+T ≤ lanfordDepth32High
  entry : ∀ {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p),
    p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) → lanfordWeightedNewton p=p →
    ∀ x : ℝ, |x|≤T →
      ‖g.orbit 16 (s+x)-((tube 0).center+x • Point.weightedRow (v 0))‖≤e 0
  step : ∀ j < 16, ∃ L ε η,
    LanfordAffineStep (tube j).center (Point.weightedRow (v j)) (tube (j+1)).center
      (Point.weightedRow (v (j+1))) T (((tube j).error:ℝ)/(unit:ℝ)) (e j) (e (j+1)) L ε η
  guards : ∀ j < 16, (tube j).WideGuards k
  upper : ∀ j < 16, 10*(tube j).a+(tube j).error ≤ 5*unit
  terminal_size : T*‖Point.weightedRow (v 16)‖+e 16≤((tube 16).error:ℝ)/(unit:ℝ)
  terminal_sign : (tube 16).RawFourNegative

theorem LanfordGrid.ForwardGridTube.wide_strict_windows {t : ForwardGridTube} {p : WienerCoeffs} {k : ℕ}
    (hp : t.Contains p) (h : t.WideGuards k) (hUp : 10*t.a+t.error ≤ 5*unit) :
    lanfordRealCoeffMap p 1<0 ∧ StrictOldReturnWindow (lanfordRealCoeffMap p) := by
  have hs := (t.scales_lower_at hp h).1
  have hn : lanfordRealCoeffMap p 1<0 := by
    rw [lanfordRealCoeffMap_endpoint]
    change (29:ℝ)/100≤lanfordUnweight p 0-1 at hs
    rw [lanfordUnweight_zero] at hs
    linarith only [hs]
  have hUpper : lanfordWienerScale (lanfordUnweight p)≤(1:ℝ)/2 := by
    have hd := (abs_le.mp (t.scale_difference hp)).2
    have hN : (10:ℝ)*(t.a:ℝ)+(t.error:ℝ)≤5*(unit:ℝ) := by exact_mod_cast hUp
    have hh := div_le_div_of_nonneg_right hN unitR_pos.le
    rw [add_div,mul_div_assoc,mul_div_cancel_right₀ _ unitR_pos.ne'] at hh
    linarith only [hd,hh]
  exact ⟨hn,lanford_forward_strict_real_window hs hUpper
    (Ball.guard_norm (t.input_sound hp) h.outer)⟩

theorem WorkingShellReplay.reference {s T tube v e k}
    (h : WorkingShellReplay s T tube v e k) {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) (hN : lanfordWeightedNewton p=p) :
    (∀ j < 32, ∀ z∈Icc (s-T) (s+T), let H := lanfordRealCoeffMap (g.orbit j z)
      H 1<0 ∧ StrictOldReturnWindow H ∧
        EqOn (normalizedRealReturn H) (lanfordRealCoeffMap (g.orbit (j+1) z)) (Icc (-1:ℝ) 1)) ∧
    ∀ z∈Icc (s-T) (s+T), let H := lanfordRealCoeffMap (g.orbit 32 z)
      H 1∈Ioo (-1:ℝ) 0 ∧ H (H 1)∈Ioo (0:ℝ) 1 ∧ (H^[4]) 0<0 := by
  let Ψ := fun x => g.orbit 16 (s+x)
  have hAff : LanfordAffineTube Ψ (fun j => (tube j).center) (fun j => Point.weightedRow (v j)) T e 16 := by
    refine ⟨h.entry g hp hN,fun j hj => ?_⟩
    obtain ⟨L,ε,η,ht⟩ := h.step j hj
    exact ⟨_,L,ε,η,ht⟩
  have hR (z : ℝ) (hz : z∈Icc (s-T) (s+T)) : |z-s|≤T := by
    exact abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hI (z : ℝ) (j : ℕ) :
      (lanfordWeightedReturn^[j]) (Ψ (z-s))=g.orbit (j+16) z := by
    unfold Ψ LanfordCertifiedPhaseGraph.orbit
    rw [show s+(z-s)=z by ring,←iterate_add_apply]
  constructor
  · intro n hn z hz
    let q := g.orbit n z
    have hz' : z∈Icc (0:ℝ) lanfordDepth32High := ⟨h.low.le.trans hz.1,hz.2.trans h.high⟩
    have hQ (D : LanfordForwardDomain (lanfordUnweight q)) :
        EqOn (normalizedRealReturn (lanfordRealCoeffMap q))
          (lanfordRealCoeffMap (g.orbit (n+1) z)) (Icc (-1:ℝ) 1) := by
      intro y hy
      have hh := lanfordWeightedReturn_real_intertwines_forward D (abs_le.mpr hy)
      change normalizedRealReturn (lanfordRealCoeffMap q) y=
        lanfordRealCoeffMap ((lanfordWeightedReturn^[n+1]) (g.seed z)) y
      rw [iterate_succ_apply']
      exact hh.symm
    by_cases hn' : n≤16
    · have hS := (g.broad_seed_preparation hp hN).2
      have hP := lanford_depth32_prefix_sixteen g.seed (Subset.rfl : Icc (0:ℝ) lanfordDepth32High ⊆ _)
        (fun z hz => (hS z hz).2.2) z hz' n hn'
      exact ⟨hP.2.2.trans_lt (by norm_num),lanford_strict_real_window_of_ball hP.2.1,
        hQ (lanfordUnweight_domain_of_weighted_dist hP.2.1).forwardDomain⟩
    · let j := n-16
      have hj : j<16 := by dsimp only [j]; omega
      obtain ⟨_,_,_,hS⟩ := h.step j hj
      have he := hAff.error (hR z hz) j hj.le
      rw [hI,show j+16=n by dsimp only [j]; omega] at he
      have hB := hS.in_ball (hR z hz) he
      have hC : (tube j).Contains q := by
        simpa only [ForwardGridTube.Contains,Metric.mem_closedBall,dist_eq_norm] using hB
      have hW := (tube j).wide_strict_windows hC (h.guards j hj) (h.upper j hj)
      exact ⟨hW.1,hW.2,hQ ((tube j).domain_at hC (h.guards j hj))⟩
  · intro z hz
    have hCheck := hAff.raw_four_negative (t:=tube 16)
      (by simpa only [sub_self,norm_zero,zero_add] using h.terminal_size)
      h.terminal_sign _ (hR z hz)
    dsimp only at hCheck ⊢
    rwa [hI] at hCheck

theorem WorkingShellReplay.physical_exclusion {s T tube v e k}
    (h : WorkingShellReplay s T tube v e k) :
    ∃ (lam : ℝ) (A : ℝ → ℝ),
      (4669201609101:ℝ)/10^12 ≤ lam ∧ lam ≤ (4669201609105:ℝ)/10^12 ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar ∈ Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ z∈Icc (s-T) (s+T),
          let p := physicalParameter pStar eps (d*A z*((Real.sqrt lam)⁻¹)^n)
          p∈Ioo 0 1 ∧ ¬ IsPeriodicPt (fun x => p*f x) (2^(n+34)) critical :=
  exists_lanford_physical_exclusion_of_reference (I:=Icc (s-T) (s+T)) isCompact_Icc
    (fun _ hx => ⟨h.low.trans_le hx.1,hx.2.trans h.high⟩) (fun g hp hN => h.reference g hp hN)

/-- Reference certificates can be combined before the signed family is
chosen. A compact union of covered trial points therefore gives one
physical shape and one eventual depth bound for the entire cover. -/
theorem exists_lanford_working_shell_exclusion_of_cover {I : Set ℝ}
    (hI : IsCompact I) (hIpos : I ⊆ Ioc (0:ℝ) lanfordDepth32High)
    (hCover : ∀ z∈I, ∃ (s T : ℝ) (ts : ℕ → ForwardGridTube) (v : ℕ → Row)
        (e : ℕ → ℝ) (k : ℕ), WorkingShellReplay s T ts v e k ∧ z∈Icc (s-T) (s+T)) :
    ∃ (lam : ℝ) (A : ℝ → ℝ),
      (4669201609101:ℝ)/10^12 ≤ lam ∧ lam ≤ (4669201609105:ℝ)/10^12 ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar ∈ Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ z∈I,
          let p := physicalParameter pStar eps (d*A z*((Real.sqrt lam)⁻¹)^n)
          p∈Ioo 0 1 ∧ ¬ IsPeriodicPt (fun x => p*f x) (2^(n+34)) critical := by
  apply exists_lanford_physical_exclusion_of_reference hI hIpos
  intro p g hp hN
  constructor
  · intro j hj z hz
    obtain ⟨s,T,ts,v,e,k,hr,hm⟩ := hCover z hz
    exact (hr.reference g hp hN).1 j hj z hm
  · intro z hz
    obtain ⟨s,T,ts,v,e,k,hr,hm⟩ := hCover z hz
    exact (hr.reference g hp hN).2 z hm

/-- A chain of neighboring interval certificates covers its entire
closed span, including the common boundaries. -/
theorem working_shell_adjacent_cell {a : ℕ→ℝ} {N : ℕ} (hN : 0<N)
    {z : ℝ} (hz : z∈Icc (a 0) (a N)) :
    ∃ j < N, z∈Icc (a j) (a (j+1)) := by
  induction N with
  | zero => exact (Nat.lt_irrefl 0 hN).elim
  | succ N ih =>
    by_cases hz' : z≤a N
    · by_cases h : 0<N
      · obtain ⟨j,hj,ht⟩ := ih h ⟨hz.1,hz'⟩
        exact ⟨j,hj.trans (Nat.lt_succ_self N),ht⟩
      · have h0 : N=0 := Nat.eq_zero_of_not_pos h
        subst N
        exact ⟨0,Nat.zero_lt_succ _,hz⟩
    · exact ⟨N,Nat.lt_succ_self N,⟨(lt_of_not_ge hz').le,hz.2⟩⟩

/-- Certificates on adjacent intervals may use different caps. Their
common parameter endpoints determine one excluded physical shell. -/
theorem exists_lanford_working_shell_exclusion_of_adjacent_cells {a : ℕ→ℝ} {N : ℕ}
    (hN : 0<N) (h0 : 0<a 0) (hEnd : a N≤lanfordDepth32High)
    (hCells : ∀ j < N, ∃ (ts : ℕ→ForwardGridTube) (v : ℕ→Row) (e : ℕ→ℝ) (k : ℕ),
      WorkingShellReplay ((a j+a (j+1))/2) ((a (j+1)-a j)/2) ts v e k) :
    ∃ (lam : ℝ) (A : ℝ → ℝ),
      (4669201609101:ℝ)/10^12 ≤ lam ∧ lam ≤ (4669201609105:ℝ)/10^12 ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar ∈ Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ z∈Icc (a 0) (a N),
          let p := physicalParameter pStar eps (d*A z*((Real.sqrt lam)⁻¹)^n)
          p∈Ioo 0 1 ∧ ¬ IsPeriodicPt (fun x => p*f x) (2^(n+34)) critical := by
  apply exists_lanford_working_shell_exclusion_of_cover isCompact_Icc
    (fun _ hz => ⟨h0.trans_le hz.1,hz.2.trans hEnd⟩)
  intro z hz
  obtain ⟨j,hj,ht⟩ := working_shell_adjacent_cell hN hz
  obtain ⟨ts,v,e,k,hr⟩ := hCells j hj
  refine ⟨(a j+a (j+1))/2,(a (j+1)-a j)/2,ts,v,e,k,hr,?_⟩
  exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩

#print axioms WorkingShellReplay.reference
#print axioms WorkingShellReplay.physical_exclusion
#print axioms exists_lanford_working_shell_exclusion_of_cover
#print axioms working_shell_adjacent_cell
#print axioms exists_lanford_working_shell_exclusion_of_adjacent_cells

end
end FeigenbaumTangency
