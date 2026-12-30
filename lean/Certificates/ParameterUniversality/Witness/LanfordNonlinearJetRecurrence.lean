import Witness.LanfordNonlinearStrongJet

namespace FeigenbaumTangency
open Set Function
noncomputable section

/-- Norm of the smooth direction in the corresponding completed old jets. -/
def oldDirectionJetNorm (m : ℕ) (h : oldSmoothEvenDirections) : ℝ :=
  ‖oldRealJetDense m h‖

theorem oldDirectionJetNorm_nonneg (m : ℕ) (h : oldSmoothEvenDirections) :
    0≤oldDirectionJetNorm m h := norm_nonneg _

theorem oldDirectionJetNorm_bound (m : ℕ) (h : oldSmoothEvenDirections) :
    FiniteJetBound m h.val (Icc (-1:ℝ) 1) (oldDirectionJetNorm m h) :=
  (oldRealFullJet_norm_iff m h.val h.property.1 (oldDirectionJetNorm_nonneg m h)).1 le_rfl

theorem oldDirectionJetNorm_mono {m n : ℕ} (hm : m≤n) (h : oldSmoothEvenDirections) :
    oldDirectionJetNorm m h≤oldDirectionJetNorm n h :=
  (oldRealFullJet_norm_iff m h.val h.property.1 (oldDirectionJetNorm_nonneg n h)).2
    ((oldDirectionJetNorm_bound n h).weaken hm le_rfl)

/-- Actual one-step pair of estimates in the original third and fourth
norms: weak quadratic error and contracting top fourth jet. -/
theorem LanfordBranchSetup.real_nonlinear_strong_weak_step
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν) :
    ∃ ε>0, ∃ C≥0, ∃ K≥0, ∀ h : oldSmoothEvenDirections,
      oldDirectionJetNorm 4 h≤ε →
      MapsTo (F+h.val) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) ∧
      ∃ d : oldSmoothEvenDirections,
        d.val=normalizedRealReturn (F+h.val)-normalizedRealReturn F ∧
        ‖oldRealJetDense 3 d-B.realJetLinearReturn 3 (oldRealJetDense 3 h)‖ ≤
          K*(oldDirectionJetNorm 4 h)^2 ∧
        oldDirectionJetNorm 4 d ≤ max (oldDirectionJetNorm 3 d)
          ((7:ℝ)/10*oldDirectionJetNorm 4 h+C*oldDirectionJetNorm 3 h) := by
  obtain ⟨r,hr,K,hK,hWeak⟩ := B.real_nonlinear_return_weak_jet_error
  obtain ⟨C,hC,hStrong⟩ := B.real_nonlinear_top_fourth_bound HB
  refine ⟨min r (1/100),lt_min hr (by norm_num),C,hC,K,hK,fun h hh => ?_⟩
  obtain ⟨hMap,d,hd,hD⟩ := hWeak h (hh.trans (min_le_left _ _))
  refine ⟨hMap,d,hd,hD,?_⟩
  apply (oldRealFullJet_norm_iff 4 d.val d.property.1
    ((oldDirectionJetNorm_nonneg 3 d).trans (le_max_left _ _))).2
  intro j hj x hx
  by_cases h3 : j≤3
  · exact (oldDirectionJetNorm_bound 3 d j h3 x hx).trans (le_max_left _ _)
  · have he : j=4 := by omega
    subst j
    rw [hd]
    exact (hStrong h (oldDirectionJetNorm 3 h) (oldDirectionJetNorm 4 h)
      ⟨oldDirectionJetNorm_nonneg 3 h,(oldDirectionJetNorm_mono (by decide : 3≤4) h).trans
        (hh.trans (min_le_right _ _))⟩ (oldDirectionJetNorm_nonneg 4 h)
      (oldDirectionJetNorm_bound 3 h) (fun x hx => oldDirectionJetNorm_bound 4 h 4 le_rfl x hx)
      x hx).trans (le_max_right _ _)

theorem exists_lanford_actual_nonlinear_strong_weak_step :
    ∃ p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1) ∧
        ∃ ε>0, ∃ C≥0, ∃ K≥0, ∀ h : oldSmoothEvenDirections, oldDirectionJetNorm 4 h≤ε →
          MapsTo (F+h.val) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) ∧
          ∃ d : oldSmoothEvenDirections,
            d.val=normalizedRealReturn (F+h.val)-normalizedRealReturn F ∧
            ‖oldRealJetDense 3 d-B.realJetLinearReturn 3 (oldRealJetDense 3 h)‖ ≤
              K*(oldDirectionJetNorm 4 h)^2 ∧
            oldDirectionJetNorm 4 d ≤ max (oldDirectionJetNorm 3 d)
              ((7:ℝ)/10*oldDirectionJetNorm 4 h+C*oldDirectionJetNorm 3 h) := by
  obtain ⟨p,hp,hFix,F,a,ψ,W,U,q,B,hEq,_⟩ := exists_lanford_real_fixed_point_certified
  have hpO := lanford_certified_fixed_point_mem_open_ball (Metric.mem_closedBall.mpr hp) hFix
  exact ⟨p,hpO,hFix,F,a,ψ,W,U,q,B,B.normalized_return_fixed_of_equation hEq,
    B.real_nonlinear_strong_weak_step (lanford_enclosure_of_weighted_dist hp)⟩

/-- Discrete strong-norm propagation with explicit discounting on a finite
prefix. It applies as long as the nonlinear return stays in the local domain. -/
theorem discounted_prefix_bound (X b : ℕ→ℝ) {ρ : ℝ} (hρ : 0≤ρ) (N : ℕ)
    (h : ∀ k<N, X (k+1)≤ρ*X k+b k) :
    X N ≤ ρ^N*X 0+∑ k ∈ Finset.range N, ρ^(N-(k+1))*b k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hI := ih (fun k hk => h k (hk.trans (Nat.lt_succ_self _)))
    calc
      X (N+1) ≤ ρ*X N+b N := h N (Nat.lt_succ_self _)
      _ ≤ ρ*(ρ^N*X 0+∑ k ∈ Finset.range N, ρ^(N-(k+1))*b k)+b N :=
        add_le_add (mul_le_mul_of_nonneg_left hI hρ) le_rfl
      _ = ρ^(N+1)*X 0+∑ k ∈ Finset.range (N+1), ρ^(N+1-(k+1))*b k := by
        rw [Finset.sum_range_succ,show N+1-(N+1)=0 by omega,pow_zero,one_mul,mul_add,Finset.mul_sum,pow_succ']
        have he : (∑ k ∈ Finset.range N, ρ*(ρ^(N-(k+1))*b k)) =
          ∑ k ∈ Finset.range N, ρ^(N+1-(k+1))*b k := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk' := Finset.mem_range.mp hk
          rw [show N+1-(k+1)=(N-(k+1))+1 by omega,pow_succ',mul_assoc]
        rw [he]
        ring

/-- Sum the actual top-jet recurrence along a local finite orbit.
The forcing terms are third-jet norms of that same orbit. -/
theorem LanfordBranchSetup.real_nonlinear_strong_prefix
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1)) :
    ∃ ε>0, ∃ C≥0, ∃ K≥0, ∀ (G : ℝ→ℝ) (h : ℕ → oldSmoothEvenDirections) (n : ℕ),
      EqOn G (F+(h 0).val) (Icc (-1:ℝ) 1) →
      (∀ k<n, oldDirectionJetNorm 4 (h k)≤ε ∧
        (h (k+1)).val=normalizedRealReturn (F+(h k).val)-normalizedRealReturn F) →
      (∀ k≤n, EqOn ((normalizedRealReturn^[k]) G) (F+(h k).val) (Icc (-1:ℝ) 1)) ∧
      (∀ k<n, ‖oldRealJetDense 3 (h (k+1))-B.realJetLinearReturn 3 (oldRealJetDense 3 (h k))‖ ≤
        K*(oldDirectionJetNorm 4 (h k))^2) ∧
      oldDirectionJetNorm 4 (h n) ≤ ((7:ℝ)/10)^n*oldDirectionJetNorm 4 (h 0)+
        ∑ k ∈ Finset.range n, ((7:ℝ)/10)^(n-(k+1))*
          (oldDirectionJetNorm 3 (h (k+1))+C*oldDirectionJetNorm 3 (h k)) := by
  obtain ⟨ε,hε,C,hC,K,hK,hStep⟩ := B.real_nonlinear_strong_weak_step HB
  refine ⟨ε,hε,C,hC,K,hK,fun G h n hInput hh => ?_⟩
  have hBoth (k : ℕ) (hk : k<n) :
      ‖oldRealJetDense 3 (h (k+1))-B.realJetLinearReturn 3 (oldRealJetDense 3 (h k))‖ ≤
          K*(oldDirectionJetNorm 4 (h k))^2 ∧
      oldDirectionJetNorm 4 (h (k+1)) ≤ max (oldDirectionJetNorm 3 (h (k+1)))
        ((7:ℝ)/10*oldDirectionJetNorm 4 (h k)+C*oldDirectionJetNorm 3 (h k)) := by
    obtain ⟨hm,d,hd,hWeak,hStrong⟩ := hStep (h k) (hh k hk).1
    have he : d=h (k+1) := Subtype.ext (hd.trans (hh k hk).2.symm)
    rw [he] at hWeak hStrong
    exact ⟨hWeak,hStrong⟩
  let I := Icc (-1:ℝ) 1
  have hOrbit (k : ℕ) (hk : k≤n) :
      EqOn ((normalizedRealReturn^[k]) G) (F+(h k).val) I := by
    induction k with
    | zero => exact hInput
    | succ k ih =>
      have hkn : k<n := by omega
      let g := F+(h k).val
      have hG : MapsTo g I I := (hStep (h k) (hh k hkn).1).1
      have hS : MapsTo (fun x => g 1*x) I I := by
        intro x hx
        apply abs_le.mp
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans
          (abs_le.mpr (hG (by norm_num [I] : (1:ℝ)∈I)))
      have hR := normalizedRealReturn_eqOn_preserved (by norm_num [I] : (1:ℝ)∈I)
        hS hG (ih hkn.le)
      have hNext : EqOn (normalizedRealReturn g) (F+(h (k+1)).val) I := by
        intro x hx
        have hh' := congrFun (hh k hkn).2 x
        change (h (k+1)).val x=normalizedRealReturn g x-normalizedRealReturn F x at hh'
        change normalizedRealReturn g x=F x+(h (k+1)).val x
        linarith only [hh',hFix hx]
      rw [iterate_succ_apply']
      exact hR.trans hNext
  refine ⟨hOrbit,fun k hk => (hBoth k hk).1,?_⟩
  apply discounted_prefix_bound (fun k => oldDirectionJetNorm 4 (h k))
    (fun k => oldDirectionJetNorm 3 (h (k+1))+C*oldDirectionJetNorm 3 (h k))
    (by norm_num : (0:ℝ)≤7/10) n
  intro k hk
  have h0 := (hBoth k hk).2
  refine h0.trans (max_le ?_ ?_)
  · linarith only [oldDirectionJetNorm_nonneg 4 (h k),mul_nonneg hC (oldDirectionJetNorm_nonneg 3 (h k))]
  · linarith only [oldDirectionJetNorm_nonneg 3 (h (k+1))]

#print axioms LanfordBranchSetup.real_nonlinear_strong_weak_step
#print axioms exists_lanford_actual_nonlinear_strong_weak_step
#print axioms LanfordBranchSetup.real_nonlinear_strong_prefix
end
end FeigenbaumTangency
