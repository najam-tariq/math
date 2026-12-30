import NT.NetworkScience.IsolatedCenter.Tube

namespace Flock

open ComplexConjugate Set Metric Finset

abbrev Agent := Option Pt
abbrev Config := Agent → ℂ
abbrev State := Config × Config

noncomputable section

def outer (q : Config) : Shape := fun i=>q (some i)
def mean (x : Shape) : ℂ := (∑ i, x i)/30
def centered (x : Shape) : Shape := fun i=>x i-mean x
def shapeOf (q : Config) := centered (outer q)
def outerMean (q : Config) := mean (outer q)

def assemble (y : Shape) (m z : ℂ) : Config
  | none => z
  | some i => y i+m

theorem assemble_split (q : Config) :
    assemble (shapeOf q) (outerMean q) (q none) = q := by
  funext i
  cases i with
  | none => rfl
  | some i => change q (some i)-outerMean q+outerMean q=q (some i); ring

theorem mean_assemble {y : Shape} (hy : ∑ i, y i=0) (m z : ℂ) :
    outerMean (assemble y m z)=m := by
  unfold outerMean mean outer
  simp [assemble,Finset.sum_add_distrib,hy,nsmul_eq_mul]

theorem centered_sum (y : Shape) : ∑ i, centered y i=0 := by
  unfold centered mean
  rw [sum_sub_distrib]
  simp [nsmul_eq_mul]
  ring

theorem shape_assemble {y : Shape} (hy : ∑ i, y i=0) (m z : ℂ) :
    shapeOf (assemble y m z)=y := by
  funext i
  change y i + m-outerMean (assemble y m z)=y i
  rw [mean_assemble hy,add_sub_cancel_right]

theorem split_continuous : Continuous shapeOf ∧ Continuous outerMean := by
  have hm : Continuous outerMean := by
    unfold outerMean mean outer
    exact (continuous_finset_sum _ (fun i _=>continuous_apply (some i))).div_const _
  exact ⟨continuous_pi (fun i=>(continuous_apply (some i)).sub hm),hm⟩

theorem J_assemble {y : Shape} (hy : ∑ i, y i=0) (m z : ℂ) :
    J (assemble y m z)=J y+(30*‖m‖^2+‖z‖^2)/2 := by
  unfold J
  rw [Fintype.sum_option]
  have hh (i : Pt) : ‖y i+m‖^2=‖y i‖^2+‖m‖^2+2*(y i*conj m).re := by
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_add]
  change (‖z‖^2+∑ i : Pt, ‖y i+m‖^2)/2 = _
  simp_rw [hh,Finset.sum_add_distrib,←Finset.mul_sum,←Complex.re_sum,←Finset.sum_mul,hy,zero_mul,
    Complex.zero_re,mul_zero,add_zero]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

/-- Eq. (14). The diagonal is excluded before integration. -/
def publishedV (q : Config) : ℝ :=
  (∑ i : Agent, ∑ j ∈ Finset.univ.erase i, publishedPair ‖q j-q i‖)/2

/-- Eq. (35), with all 31 position coordinates. -/
def publishedU (lam : ℝ) (q : Config) : ℝ := publishedV q + lam*J q

def neighborhoodRadius : ℝ := 1/40

theorem neighborhoodRadius_pos : 0 < neighborhoodRadius := by norm_num [neighborhoodRadius]

def Board (q : Config) : Prop :=
  ClosedTube (shapeOf q) ∧ ‖outerMean q‖ ≤ neighborhoodRadius ∧ ‖q none‖ ≤ neighborhoodRadius

def BoardInner (q : Config) : Prop :=
  Inner (shapeOf q) ∧ ‖outerMean q‖ < neighborhoodRadius ∧ ‖q none‖ < neighborhoodRadius

theorem board_closed : IsClosed {q : Config | Board q} := by
  change IsClosed ((shapeOf ⁻¹' {y : Shape | ClosedTube y})∩
    ({q : Config | ‖outerMean q‖ ≤ neighborhoodRadius} ∩ {q : Config | ‖q none‖ ≤ neighborhoodRadius}))
  exact (closedTube_compact.isClosed.preimage split_continuous.1).inter
    ((isClosed_le split_continuous.2.norm continuous_const).inter
      (isClosed_le (continuous_apply none).norm continuous_const))

theorem boardInner_open : IsOpen {q : Config | BoardInner q} := by
  change IsOpen ((shapeOf ⁻¹' {y : Shape | Inner y})∩
    ({q : Config | ‖outerMean q‖ < neighborhoodRadius} ∩ {q : Config | ‖q none‖ < neighborhoodRadius}))
  exact (inner_open.preimage split_continuous.1).inter
    ((isOpen_lt split_continuous.2.norm continuous_const).inter
      (isOpen_lt (continuous_apply none).norm continuous_const))

theorem boardInner_board {q : Config} (hq : BoardInner q) : Board q := by
  obtain ⟨⟨r,hr,hc⟩,hmean,hz⟩ := hq
  exact ⟨⟨centered_sum _,r,hr,fun i=>(hc i).le⟩,hmean.le,hz.le⟩

theorem board_center_gap {y : Shape} (hy : ClosedTube y) {m z : ℂ}
    (hm : ‖m‖≤neighborhoodRadius) (hz : ‖z‖≤neighborhoodRadius) (i : Pt) :
    cutoff < ‖y i+m-z‖ := by
  have h := (abs_norm_sub_norm_le (y i+m-z) (y i)).trans
    (show ‖(y i+m-z)-y i‖ ≤ 2*neighborhoodRadius from by
      rw [show (y i+m-z)-y i=m-z by ring]
      exact (norm_sub_le _ _).trans (by linarith))
  have h' := (cutoff_gaps hy).1 i
  have h'' := (abs_le.mp h).1
  norm_num [neighborhoodRadius] at h''
  linarith

def outsideTerm : Agent → Agent → ℝ
  | none,none => 0
  | none,some _ => pair cutoff
  | some _,none => pair cutoff
  | some i,some j => if i=j ∨ qdiff i j=1 then 0 else pair cutoff

def insideTerm (y : Shape) : Agent → Agent → ℝ
  | some i,some j => activeTerm y i j
  | _,_ => 0

def baseline : ℝ := (∑ a : Agent, ∑ b : Agent, outsideTerm a b)/2

private theorem diagonal_qdiff (i : Pt) : qdiff i i=0 := by simp [qdiff,qint]

theorem split_summand {y : Shape} (hy : ClosedTube y) {m z : ℂ}
    (hm : ‖m‖≤neighborhoodRadius) (hz : ‖z‖≤neighborhoodRadius) (i j : Agent) :
    (if i=j then 0 else publishedPair ‖assemble y m z j-assemble y m z i‖) =
      insideTerm y i j + outsideTerm i j := by
  cases i with
  | none =>
    cases j with
    | none => simp [insideTerm,outsideTerm]
    | some j =>
      simp only [reduceCtorEq,if_false,assemble,insideTerm,outsideTerm,zero_add,published_pair_eq]
      exact pair_cut (board_center_gap hy hm hz j).le
  | some i =>
    cases j with
    | none =>
      simp only [reduceCtorEq,if_false,assemble,insideTerm,outsideTerm,zero_add,published_pair_eq]
      rw [norm_sub_rev z (y i + m)]
      exact pair_cut (board_center_gap hy hm hz i).le
    | some j =>
      simp only [Option.some.injEq,assemble,insideTerm,outsideTerm]
      by_cases hij : i=j
      · subst j
        simp [activeTerm,diagonal_qdiff]
      · rw [if_neg hij,published_pair_eq,show y j+m-(y i+m)=side y i j by unfold side; ring]
        by_cases hq : qdiff i j=1
        · simp [activeTerm,hq]
        · simp only [activeTerm,if_neg hq,hij,false_or,zero_add]
          exact pair_cut ((cutoff_gaps hy).2.1 i j hij hq).le

theorem V_assemble {y : Shape} (hy : ClosedTube y) {m z : ℂ}
    (hm : ‖m‖≤neighborhoodRadius) (hz : ‖z‖≤neighborhoodRadius) :
    publishedV (assemble y m z)=W y+baseline := by
  have hs (i : Agent) : ∑ j ∈ Finset.univ.erase i,
      publishedPair ‖assemble y m z j-assemble y m z i‖ =
      ∑ j : Agent, (insideTerm y i j+outsideTerm i j) := by
    have hs' : Finset.univ.erase i = Finset.univ.filter (fun j : Agent=>i≠j) := by
      ext j
      simp [ne_comm]
    rw [hs',Finset.sum_filter]
    refine sum_congr rfl (fun j _=>?_ )
    by_cases h : i=j
    · simpa [h] using split_summand hy hm hz i j
    · simpa [h] using split_summand hy hm hz i j
  have hi : ∑ i : Agent, ∑ j : Agent, insideTerm y i j = ∑ i : Pt, ∑ j : Pt, activeTerm y i j := by
    rw [Fintype.sum_option]
    have h₀ : (∑ j : Agent, insideTerm y none j)=0 := by
      rw [Fintype.sum_option]
      simp [insideTerm]
    have h₁ (i : Pt) : (∑ j : Agent, insideTerm y (some i) j)= ∑ j : Pt, activeTerm y i j := by
      rw [Fintype.sum_option]
      simp [insideTerm]
    rw [h₀,zero_add]
    exact sum_congr rfl (fun i _=>h₁ i)
  unfold publishedV W baseline
  simp_rw [hs,Finset.sum_add_distrib,hi]
  ring

theorem U_assemble (lam : ℝ) {y : Shape} (hy : ClosedTube y) {m z : ℂ}
    (hm : ‖m‖≤neighborhoodRadius) (hz : ‖z‖≤neighborhoodRadius) :
    publishedU lam (assemble y m z) =
      baseline+shapeEnergy lam y+(lam/2)*(30*‖m‖^2+‖z‖^2) := by
  rw [publishedU,V_assemble hy hm hz,J_assemble hy.1,shapeEnergy]
  ring

theorem U_board (lam : ℝ) {q : Config} (hq : Board q) :
    publishedU lam q = baseline+shapeEnergy lam (shapeOf q)+
      (lam/2)*(30*‖outerMean q‖^2+‖q none‖^2) := by
  simpa only [assemble_split] using U_assemble lam hq.1 hq.2.1 hq.2.2

theorem V_cont : Continuous publishedV := by
  unfold publishedV
  have hp : Continuous publishedPair := by
    have he : publishedPair = pair := funext published_pair_eq
    rw [he]
    exact pair_cont
  apply Continuous.div_const
  exact continuous_finset_sum _ (fun i _=>continuous_finset_sum _ (fun j _=>
    hp.comp (((continuous_apply j).sub (continuous_apply i)).norm)))

theorem U_cont (lam : ℝ) : Continuous (publishedU lam) :=
  V_cont.add (continuous_const.mul J_cont)

#print axioms V_assemble
#print axioms U_board
end
end Flock
