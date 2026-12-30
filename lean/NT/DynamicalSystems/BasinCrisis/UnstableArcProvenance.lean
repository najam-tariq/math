import NT.DynamicalSystems.BasinCrisis.UnstablePrefixInputLaw

namespace BasinCrisis

open Set Filter Function MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction BasinCrisis

noncomputable section

def forwardLiftGraphPoint (L : LiftState→LiftState) (p : LiftState) {r ρ : ℝ}
    (n : ℕ) (u : LocalLiftGraphSpace p r ρ × LocalGraphBase r) : LiftState :=
  (L^[n]) (liftGraphPoint p u.1 u.2)

theorem forwardLiftGraphPoint_continuous {L : LiftState→LiftState} (hL : Continuous L)
    (p : LiftState) {r ρ : ℝ} (n : ℕ) :
    Continuous (forwardLiftGraphPoint L p (r:=r) (ρ:=ρ) n) :=
  (hL.iterate n).comp ((continuous_const.add (continuous_subtype_val.comp continuous_snd)).prodMk
    ((continuous_subtype_val.comp continuous_fst).eval continuous_snd))

def ForwardArcChartAtIndex (L : LiftState→LiftState) (p : LiftState) {r ρ lo hi : ℝ}
    (g : LocalLiftGraphSpace p r ρ) (n : ℕ) (j : ℤ) (Γ : HistoryCharts (BandState lo hi)) : Prop :=
  ∀ t : PlaqueInterval, ∃ x : LocalGraphBase r,
    (forwardLiftGraphPoint L p n (g,x)).1=(j:ℝ)+t.val ∧
    liftProjection (forwardLiftGraphPoint L p n (g,x))=((Γ 0).1 t).val

def forwardArcChartPairs (L : LiftState→LiftState) (p : LiftState) {r ρ lo hi : ℝ}
    (n : ℕ) (J : Finset ℤ) :
    Set (LocalLiftGraphSpace p r ρ × HistoryCharts (BandState lo hi)) :=
  {u | ∃ j∈J, ForwardArcChartAtIndex L p u.1 n j u.2}

def unstableForwardTailCharts (L : LiftState→LiftState) (p : LiftState) {r ρ lo hi : ℝ}
    (g : LocalLiftGraphSpace p r ρ) (N : ℕ) : Set (HistoryCharts (BandState lo hi)) :=
  closure {Γ | ∃ n≥N, ∃ j : ℤ, ForwardArcChartAtIndex L p g n j Γ}

theorem forwardArcChartPairs_closed {L : LiftState→LiftState} (hL : Continuous L)
    (p : LiftState) {r ρ lo hi : ℝ} (n : ℕ) (J : Finset ℤ) :
    IsClosed (forwardArcChartPairs L p (r:=r) (ρ:=ρ) (lo:=lo) (hi:=hi) n J) := by
  let G := LocalLiftGraphSpace p r ρ
  let P := HistoryCharts (BandState lo hi)
  let I := LocalGraphBase r
  have hIndex (j : ℤ) : IsClosed {u : G×P | ForwardArcChartAtIndex L p u.1 n j u.2} := by
    let E (u : (G×P)×I) := forwardLiftGraphPoint L p n (u.1.1,u.2)
    have hE : Continuous E := (forwardLiftGraphPoint_continuous hL p n).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    let K (t : PlaqueInterval) : Set ((G×P)×I) :=
      {u | (E u).1=(j:ℝ)+t.val ∧ liftProjection (E u)=((u.1.2 0).1 t).val}
    have hK (t : PlaqueInterval) : IsClosed (K t) := by
      have hC : Continuous (fun u : (G×P)×I => ((u.1.2 0).1 t).val) :=
        continuous_subtype_val.comp ((continuous_eval_const t).comp
          (continuous_subtype_val.comp ((continuous_apply 0).comp
            (continuous_snd.comp continuous_fst))))
      exact (isClosed_eq hE.fst continuous_const).inter
        (isClosed_eq (continuous_projection_of_lift.comp hE) hC)
    rw [show {u : G×P | ForwardArcChartAtIndex L p u.1 n j u.2}=
        ⋂ t, Prod.fst '' K t by
      ext u
      constructor
      · intro hu
        apply mem_iInter.mpr
        intro t
        obtain ⟨x,hx⟩ := hu t
        exact ⟨(u,x),hx,rfl⟩
      · intro hu t
        obtain ⟨⟨u',x⟩,hx,heq⟩ := mem_iInter.mp hu t
        change u'=u at heq
        subst u'
        exact ⟨x,hx⟩]
    exact isClosed_iInter fun t => isClosedMap_fst_of_compactSpace _ (hK t)
  rw [show forwardArcChartPairs L p (r:=r) (ρ:=ρ) (lo:=lo) (hi:=hi) n J =
      ⋃ j ∈ (J : Set ℤ), {u : G×P | ForwardArcChartAtIndex L p u.1 n j u.2} by
    ext u
    simp only [forwardArcChartPairs,mem_setOf_eq,mem_iUnion,Finset.mem_coe]
    constructor
    · rintro ⟨k,hk,h⟩
      exact ⟨k,hk,h⟩
    · rintro ⟨k,hk,h⟩
      exact ⟨k,hk,h⟩]
  exact J.finite_toSet.isClosed_biUnion fun j _ => hIndex j

theorem forwardArcChart_bounded_indices {L : LiftState→LiftState} (hL : Continuous L)
    (p : LiftState) {r ρ : ℝ} (n : ℕ) :
    ∃ J : Finset ℤ, ∀ (g : LocalLiftGraphSpace p r ρ) {lo hi : ℝ}
      (Γ : HistoryCharts (BandState lo hi)) (j : ℤ),
      ForwardArcChartAtIndex L p g n j Γ → j∈J := by
  let K : Set LiftState := Icc (p.1-r) (p.1+r) ×ˢ Metric.closedBall p.2 ρ
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hC : Continuous (fun q : LiftState => |((L^[n]) q).1|) := (hL.iterate n).fst.abs
  obtain ⟨B,hB⟩ := (hK.image hC).bddAbove
  refine ⟨Finset.Icc ⌈-B⌉ ⌊B⌋,fun g lo hi Γ j hj => ?_⟩
  let t₀ : PlaqueInterval := ⟨0,by norm_num⟩
  obtain ⟨x,hx,_⟩ := hj t₀
  have hP : liftGraphPoint p g x∈K := by
    change (p.1+x.val∈Icc (p.1-r) (p.1+r)) ∧ g.val x∈Metric.closedBall p.2 ρ
    exact ⟨⟨by linarith only [x.property.1],by linarith only [x.property.2]⟩,g.property.1 x⟩
  have hV := hB (mem_image_of_mem (fun q : LiftState => |((L^[n]) q).1|) hP)
  change |(forwardLiftGraphPoint L p n (g,x)).1|≤B at hV
  rw [hx,show t₀.val=0 from rfl,add_zero] at hV
  exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (abs_le.mp hV).1,Int.le_floor.mpr (abs_le.mp hV).2⟩

theorem iterate_lift_horizontal_deck {L : LiftState→LiftState} {M : ℤ}
    (hDeck : ∀ d q, L (q+deckTranslation d 0)=L q+deckTranslation (M*d) 0)
    (n : ℕ) (q : LiftState) (d : ℤ) :
    (L^[n]) (q+deckTranslation d 0)=(L^[n]) q+deckTranslation (M^n*d) 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,hDeck,pow_succ',mul_assoc]

set_option maxHeartbeats 1000000 in
/-- A complete piece cut from the original horizontal seed at absolute
age m+n is an exact arc of the n-th image of the m-th local graph,
with an integer shift in its horizontal index. -/
theorem prefix_complete_chart_is_forward_arc
    {L : LiftState→LiftState} {p : LiftState} {M : ℤ} {r ρ lo hi : ℝ}
    (hDeck : ∀ d q, L (q+deckTranslation d 0)=L q+deckTranslation (M*d) 0)
    (W : SeedInterval) (m n : ℕ) (g : LocalLiftGraphSpace p r ρ)
    (a : C(LocalGraphBase r,ℝ)) (deck : ℤ)
    (hRange : range a=Icc W.left W.right)
    (hExact : ∀ x, (L^[m]) (a x,p.2)=liftGraphPoint p g x+deckTranslation deck 0)
    (hMono : StrictMono (fun x : ℝ => ((L^[m+n]) (x,p.2)).1))
    (J : Finset ℤ) (hJ : ∀ Γ : HistoryCharts (BandState lo hi), ∀ j : ℤ,
      ForwardArcChartAtIndex L p g n j Γ → j∈J) :
    PresentChartPropertyAt L p.2 lo hi
      {Γ | (g,Γ)∈forwardArcChartPairs L p n J} (m+n) W := by
  intro j inv Γ hj hInv hΓ
  let G (x : ℝ) := ((L^[m+n]) (x,p.2)).1
  have hIdx := Finset.mem_Ico.mp hj
  change ⌈G W.left⌉≤j ∧ j<⌊G W.right⌋ at hIdx
  have hlo : G W.left≤(j:ℝ) := (Int.le_ceil _).trans (by exact_mod_cast hIdx.1)
  have hhi' : j+1≤⌊G W.right⌋ := by omega
  have hhi : (j:ℝ)+1≤G W.right :=
    (by exact_mod_cast hhi' : (j:ℝ)+1≤(⌊G W.right⌋:ℤ)).trans (Int.floor_le _)
  let j' := j-M^n*deck
  have hArc : ForwardArcChartAtIndex L p g n j' Γ := by
    intro t
    let v := inv ((j:ℝ)+t.val)
    have hv : G v=(j:ℝ)+t.val := hInv _
    have hvMem : v∈Icc W.left W.right := by
      refine ⟨hMono.le_iff_le.mp ?_,hMono.le_iff_le.mp ?_⟩
      · change G W.left≤G v
        rw [hv]; linarith only [hlo,t.property.1]
      · change G v≤G W.right
        rw [hv]; linarith only [hhi,t.property.2]
    obtain ⟨x,hx⟩ := (show v∈range a by rwa [hRange])
    have hEq : (L^[m+n]) (v,p.2)=
        forwardLiftGraphPoint L p n (g,x)+deckTranslation (M^n*deck) 0 := by
      rw [←hx,Nat.add_comm m n,iterate_add_apply,hExact,iterate_lift_horizontal_deck hDeck]
      rfl
    refine ⟨x,?_,?_⟩
    · change ((L^[m+n]) (v,p.2)).1=_ at hv
      rw [hEq,Prod.fst_add] at hv
      change (forwardLiftGraphPoint L p n (g,x)).1+((M^n*deck:ℤ):ℝ)=_ at hv
      simp only [j',Int.cast_sub]
      linarith only [hv]
    · have he := hΓ t
      change ((Γ 0).1 t).val=liftProjection ((L^[m+n]) (v,p.2)) at he
      rw [hEq,liftProjection_add_horizontal_deck] at he
      exact he.symm
  exact ⟨j',hJ Γ j' hArc,hArc⟩

/-- The closed pointwise arc description has an actual continuous,
strictly increasing inverse parametrization. -/
theorem ForwardArcChartAtIndex.input_chart
    {L : LiftState→LiftState} (hL : Continuous L) {p : LiftState} {r ρ lo hi : ℝ}
    {g : LocalLiftGraphSpace p r ρ} {n : ℕ} {j : ℤ} {Γ : HistoryCharts (BandState lo hi)}
    (h : ForwardArcChartAtIndex L p g n j Γ)
    (hMono : StrictMono (fun x : LocalGraphBase r => (forwardLiftGraphPoint L p n (g,x)).1)) :
    ∃ a : C(PlaqueInterval,LocalGraphBase r), StrictMono a ∧ ∀ t,
      (forwardLiftGraphPoint L p n (g,a t)).1=(j:ℝ)+t.val ∧
      liftProjection (forwardLiftGraphPoint L p n (g,a t))=((Γ 0).1 t).val := by
  choose a hX hY using h
  let f (x : LocalGraphBase r) := (forwardLiftGraphPoint L p n (g,x)).1
  have hf : Continuous f := ((forwardLiftGraphPoint_continuous hL p n).comp
    (continuous_const.prodMk continuous_id)).fst
  have hE := hf.isClosedEmbedding hMono.injective
  have ha : Continuous a := hE.isEmbedding.continuous_iff.mpr (by
    rw [show f ∘ a = fun t => (j:ℝ)+t.val from funext hX]
    exact continuous_const.add continuous_subtype_val)
  refine ⟨⟨a,ha⟩,fun x y hxy => hMono.lt_iff_lt.mp ?_,fun t => ⟨hX t,hY t⟩⟩
  change (forwardLiftGraphPoint L p n (g,a x)).1<(forwardLiftGraphPoint L p n (g,a y)).1
  rw [hX,hX]
  linarith only [(show x.val<y.val from hxy)]

/-- The secant cone applies to the limiting unit-slope graph itself,
so projected complete pieces have genuine lifted inverse parameters. -/
theorem forwardLiftGraphPoint_horizontal_strictMono
    {L : LiftState→LiftState} {F : State→State} (hL : ContDiff ℝ 2 L)
    (hLift : Semiconj liftProjection L F) {lo hi : ℝ}
    (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    {p : LiftState} {r ρ : ℝ} (g : LocalLiftGraphSpace p r ρ)
    (hg : ∀ x, liftProjection (liftGraphPoint p g x)∈physicalWindow lo hi) (n : ℕ) :
    StrictMono (fun x : LocalGraphBase r => (forwardLiftGraphPoint L p n (g,x)).1) := by
  have ho (x : LocalGraphBase r) (k : ℕ) :
      (L^[k]) (liftGraphPoint p g x)∈liftProjection ⁻¹' physicalWindow lo hi := by
    change liftProjection ((L^[k]) (liftGraphPoint p g x))∈physicalWindow lo hi
    rw [hLift.iterate_right]
    exact (hIn.iterate k) (hg x)
  intro x y hxy
  have hΔ : 0<y.val-x.val := sub_pos.mpr (show x.val<y.val from hxy)
  have hC := g.property.2 y x
  rw [dist_eq_norm,one_mul,show dist y x=|y.val-x.val| by rfl,abs_of_pos hΔ] at hC
  have hK : Convex ℝ (liftProjection ⁻¹' physicalWindow lo hi) := liftHeightBand_convex lo hi
  have hPart := positive_orbit_secants hL hK D (liftGraphPoint p g x) (liftGraphPoint p g y)
    (ho x) (ho y) (by simpa only [liftGraphPoint,add_sub_add_left_eq_sub] using hΔ)
    (by simpa only [liftGraphPoint,add_sub_add_left_eq_sub] using hC) n
  exact sub_pos.mp hPart.1

/-- From a closed tail, recover one complete finite forward arc of the
actual unstable graph, uniformly close in its present chart parameter. -/
theorem unstableForwardTailCharts_exact_arc_approx
    {L : LiftState→LiftState} {F : State→State} (hL : ContDiff ℝ 2 L)
    (hLift : Semiconj liftProjection L F) {lo hi : ℝ}
    (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    {p : LiftState} {r ρ : ℝ} {g : LocalLiftGraphSpace p r ρ}
    (hg : ∀ x, liftProjection (liftGraphPoint p g x)∈physicalWindow lo hi)
    {Γ : HistoryCharts (BandState lo hi)} {N : ℕ} (hΓ : Γ∈unstableForwardTailCharts L p g N)
    {ε : ℝ} (hε : 0<ε) :
    ∃ n≥N, ∃ (j : ℤ) (a : C(PlaqueInterval,LocalGraphBase r)), StrictMono a ∧
      ∀ t, (forwardLiftGraphPoint L p n (g,a t)).1=(j:ℝ)+t.val ∧
        dist (liftProjection (forwardLiftGraphPoint L p n (g,a t))) (((Γ 0).1 t).val)<ε := by
  let P := HistoryCharts (BandState lo hi)
  let f (H : P) := (H 0).1
  let U : Set P := {H | ∃ n≥N, ∃ j : ℤ, ForwardArcChartAtIndex L p g n j H}
  have hf : Continuous f := continuous_subtype_val.comp (continuous_apply 0)
  have h : f Γ∈closure (f '' U) := mem_closure_image hf.continuousAt hΓ
  obtain ⟨_,⟨H,⟨n,hn,j,hArc⟩,rfl⟩,hDist⟩ := Metric.mem_closure_iff.1 h ε hε
  obtain ⟨a,ha,hParam⟩ := hArc.input_chart hL.continuous
    (forwardLiftGraphPoint_horizontal_strictMono hL hLift hIn D g hg n)
  refine ⟨n,hn,j,a,ha,fun t => ⟨(hParam t).1,?_⟩⟩
  rw [(hParam t).2]
  exact (ContinuousMap.dist_apply_le_dist (f:=f H) (g:=f Γ) t).trans_lt
    (by simpa only [dist_comm] using hDist)

#print axioms forwardArcChartPairs_closed
#print axioms forwardArcChart_bounded_indices
#print axioms iterate_lift_horizontal_deck
#print axioms prefix_complete_chart_is_forward_arc
#print axioms ForwardArcChartAtIndex.input_chart
#print axioms forwardLiftGraphPoint_horizontal_strictMono
#print axioms unstableForwardTailCharts_exact_arc_approx

end
end BasinCrisis
