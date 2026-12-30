import Witness.MultiplicativeCoordinate
import Witness.FirstNewRoots

namespace FeigenbaumTangency

open Filter Set Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The local real-principal-center identification required from the
straightened analytic family. In a sufficiently late neighborhood
of the accumulation parameter all periodic critical points come
from sufficiently late graph leaves, not just a subsequence of
such points. -/
structure PrincipalCenterInputs (D : QuadraticChart E) (K : CenterGraphs D)
    (G : ℝ→ℝ→ℝ) (c pStar eps : ℝ) : Prop where
  period_at_intersection : ∀ n t, t∈Ioo (-D.r) 0 → error D K n t=0 →
    minimalPeriod (G (physicalParameter pStar eps t)) c=2^n
  exhaustion_in_tails : ∀ N : ℕ, ∃ lo < pStar, ∀ p∈Ioo lo pStar,
    ∀ d > 0, IsPeriodicPt (G p) d c →
      ∃ n≥N, ∃ t∈Ioo (-D.r) 0, error D K n t=0 ∧ p=physicalParameter pStar eps t

/-- On the stated real straightening inputs the *same* sequence
whose physical gaps have ratio √δ follows the literal first-new
return-zero rule after a fixed finite seed of period 2^n₀. -/
theorem seeded_physical_gap_certificate (D : QuadraticChart E) (K : CenterGraphs D)
    {δ A pStar eps : ℝ} (hδ : 1<δ) (hA : 0<A) (hP : 0<pStar) (heps : 0<eps)
    (hscale : Tendsto (fun n : ℕ => K.graph n 0/(((Real.sqrt δ)⁻¹)^n)^2) atTop (𝓝 A))
    (G : ℝ→ℝ→ℝ) (c : ℝ) (hprincipal : PrincipalCenterInputs D K G c pStar eps) :
    ∃ n₀ : ℕ, ∃ B : ℕ→ℝ,
      StrictMono B ∧ (∀ n, B n < pStar) ∧
      (∀ n, minimalPeriod (G (B n)) c=2^n₀*2^n) ∧
      (∀ n, firstNewAfter G c (2^n₀*2^(n+1)) (B n) (B (n+1))) ∧
      Tendsto (gapRatio B) atTop (𝓝 (Real.sqrt δ)) ∧ Real.sqrt δ≠δ := by
  obtain ⟨τ,hroot,hτ,hord,hgap,hneq⟩ := physical_quadratic_gap_ratio D K hδ hA hP heps hscale
  let b := fun n => physicalParameter pStar eps (τ n)
  have hbLim : Tendsto b atTop (𝓝 pStar) := by
    have hc := ((physicalParameter_hasDerivAt pStar eps).continuousAt.tendsto).comp hτ
    simpa [Function.comp_def,physicalParameter] using hc
  have hε : ∀ᶠ n in atTop, K.epsilon n*D.C≤1/2 := by
    have hh := K.epsilon_zero.mul_const D.C
    rw [zero_mul] at hh
    exact (hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).mono (fun _ hn => hn.le)
  have htail : ∀ᶠ n in atTop,
      (τ n∈Ioo (-D.r) 0 ∧ error D K n (τ n)=0) ∧ b n < b (n+1) ∧ K.epsilon n*D.C≤1/2 :=
    hroot.and (hord.and hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp htail
  obtain ⟨lo,hlo,hclass⟩ := hprincipal.exhaustion_in_tails N
  obtain ⟨n₀,hn₀,hn₀'⟩ := ((eventually_ge_atTop N).and
    (hbLim.eventually (lt_mem_nhds hlo))).exists
  let B := fun n => b (n₀+n)
  have hordN : StrictMono (fun n => b (N+n)) := strictMono_nat_of_lt_succ (fun n => by
    simpa only [Nat.add_assoc] using (hN (N+n) (by omega)).2.1)
  have hordB : StrictMono B := strictMono_nat_of_lt_succ (fun n => by
    simpa only [Nat.add_assoc] using (hN (n₀+n) (by omega)).2.1)
  have hBupper (n : ℕ) : B n < pStar := by
    have hneg := (hN (n₀+n) (by omega)).1.1.2
    have hlt : Real.exp (τ (n₀+n)/eps)<1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (div_neg_of_neg_of_pos hneg heps)
    unfold B b physicalParameter
    simpa only [mul_one] using mul_lt_mul_of_pos_left hlt hP
  have hBperiod (n : ℕ) : minimalPeriod (G (B n)) c=2^n₀*2^n := by
    have h := (hN (n₀+n) (by omega)).1
    simpa only [B,b,pow_add] using hprincipal.period_at_intersection (n₀+n) _ h.1 h.2
  have hBclass (p : ℝ) (hp : p∈Ioo (B 0) pStar) (d : ℕ) (hd : 0<d)
      (hPer : IsPeriodicPt (G p) d c) : ∃ j, B j=p := by
    have hlow : lo<p := hn₀'.trans (by simpa only [B,add_zero] using hp.1)
    obtain ⟨n,hn,t,ht,hroot',he⟩ := hclass p ⟨hlow,hp.2⟩ d hd hPer
    have hz := (hN n hn).1
    have hEq : t=τ n := (error_strictAntiOn D K n (hN n hn).2.2).injOn
      (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hz.1) (hroot'.trans hz.2.symm)
    have hbp : b n=p := by rw [he,hEq]
    have hn' : n₀≤n := by
      by_contra! hlt
      have hlt' : n-N<n₀-N := by omega
      have hh := hordN hlt'
      change b (N+(n-N))<b (N+(n₀-N)) at hh
      rw [Nat.add_sub_of_le hn,Nat.add_sub_of_le hn₀,hbp] at hh
      exact (not_lt_of_ge (by simpa only [B,add_zero] using hp.1.le)) hh
    refine ⟨n-n₀,?_⟩
    change b (n₀+(n-n₀))=p
    rwa [Nat.add_sub_of_le hn']
  have hFirst := exact_local_centers_are_first_raw_roots
    (G:=G) (c:=c) (bStar:=pStar) (by positivity : 0<(2:ℕ)^n₀) B hordB hBupper hBperiod hBclass
  have hBl : Tendsto (gapRatio B) atTop (𝓝 (Real.sqrt δ)) := by
    have hp := hgap.comp (tendsto_add_atTop_nat n₀)
    convert hp using 1
    funext n
    simp [B,b,gapRatio,gap,add_assoc,add_left_comm,add_comm]
  exact ⟨n₀,B,hordB,hBupper,hBperiod,hFirst,hBl,hneq⟩

#print axioms seeded_physical_gap_certificate

end FeigenbaumTangency
