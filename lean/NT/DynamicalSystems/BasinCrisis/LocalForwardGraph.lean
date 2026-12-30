import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace BasinCrisis

open Set Filter Function
open scoped Topology NNReal

noncomputable section

abbrev LocalGraphBase (r : ℝ) := ↥(Icc (-r) r)

def LocalGraphSpace {Z : Type*} [MetricSpace Z] (r : ℝ) (c : Z) (ρ τ : ℝ) :
    Set C(LocalGraphBase r,Z) :=
  {g | (∀ x, dist (g x) c ≤ ρ) ∧
    ∀ x y, dist (g x) (g y) ≤ τ*dist x y}

theorem localGraphSpace_closed {Z : Type*} [MetricSpace Z] (r : ℝ) (c : Z) (ρ τ : ℝ) :
    IsClosed (LocalGraphSpace r c ρ τ) := by
  have h₁ (x : LocalGraphBase r) :
      IsClosed {g : C(LocalGraphBase r,Z) | dist (g x) c ≤ ρ} :=
    isClosed_le ((continuous_eval_const x).dist continuous_const) continuous_const
  have h₂ (x y : LocalGraphBase r) :
      IsClosed {g : C(LocalGraphBase r,Z) | dist (g x) (g y) ≤ τ*dist x y} :=
    isClosed_le ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const
  rw [show LocalGraphSpace r c ρ τ = (⋂ x, {g | dist (g x) c ≤ ρ}) ∩
    ⋂ x, ⋂ y, {g | dist (g x) (g y) ≤ τ*dist x y} by
      ext g
      simp only [LocalGraphSpace,mem_setOf_eq,mem_inter_iff,mem_iInter]]
  exact (isClosed_iInter h₁).inter (isClosed_iInter fun x => isClosed_iInter (h₂ x))

structure LocalForwardArcBounds {Z : Type*} [MetricSpace Z]
    (X : ℝ→Z→ℝ) (Y : ℝ→Z→Z) (r : ℝ) (c : Z) (ρ Λ A B d : ℝ) : Prop where
  x_mono : ∀ z∈Metric.closedBall c ρ, ∀ x y : LocalGraphBase r, x≤y →
    Λ*(y.val-x.val) ≤ X y.val z-X x.val z
  x_center : ∀ x : LocalGraphBase r, ∀ z∈Metric.closedBall c ρ, ∀ w∈Metric.closedBall c ρ,
    |X x.val z-X x.val w| ≤ A*dist z w
  y_horizontal : ∀ x y : LocalGraphBase r, ∀ z∈Metric.closedBall c ρ,
    dist (Y x.val z) (Y y.val z) ≤ B*dist x y
  y_center : ∀ x : LocalGraphBase r, ∀ z∈Metric.closedBall c ρ, ∀ w∈Metric.closedBall c ρ,
    dist (Y x.val z) (Y x.val w) ≤ d*dist z w
  x_cont : Continuous (fun p : ℝ×Z => X p.1 p.2)
  x_fixed : X 0 c=0
  y_fixed : Y 0 c=c

theorem LocalForwardArcBounds.along_graph_lower {Z : Type*} [MetricSpace Z]
    {X : ℝ→Z→ℝ} {Y : ℝ→Z→Z} {r ρ Λ A B d τ : ℝ} {c : Z}
    (h : LocalForwardArcBounds X Y r c ρ Λ A B d) (hA : 0≤A)
    {g : C(LocalGraphBase r,Z)} (hg : g∈LocalGraphSpace r c ρ τ)
    (x y : LocalGraphBase r) (hxy : x≤y) :
    (Λ-A*τ)*(y.val-x.val) ≤ X y.val (g y)-X x.val (g x) := by
  have hCross := (neg_abs_le (X y.val (g y)-X y.val (g x))).trans' <|
    neg_le_neg ((h.x_center y _ (hg.1 y) _ (hg.1 x)).trans (mul_le_mul_of_nonneg_left (hg.2 y x) hA))
  change x.val≤y.val at hxy
  rw [show dist y x=|y.val-x.val| by rfl,abs_of_nonneg (sub_nonneg.mpr hxy)] at hCross
  linarith only [h.x_mono _ (hg.1 x) x y hxy,hCross]

theorem LocalForwardArcBounds.along_graph_dist_lower {Z : Type*} [MetricSpace Z]
    {X : ℝ→Z→ℝ} {Y : ℝ→Z→Z} {r ρ Λ A B d τ : ℝ} {c : Z}
    (h : LocalForwardArcBounds X Y r c ρ Λ A B d) (hA : 0≤A)
    {g : C(LocalGraphBase r,Z)} (hg : g∈LocalGraphSpace r c ρ τ)
    (x y : LocalGraphBase r) :
    (Λ-A*τ)*dist x y ≤ |X x.val (g x)-X y.val (g y)| := by
  rcases le_total x y with hxy|hyx
  · rw [dist_comm x y,show dist y x=|y.val-x.val| by rfl,
      abs_of_nonneg (sub_nonneg.mpr (show x.val≤y.val from hxy)),abs_sub_comm]
    exact (h.along_graph_lower hA hg x y hxy).trans (le_abs_self _)
  · rw [show dist x y=|x.val-y.val| by rfl,abs_of_nonneg (sub_nonneg.mpr (show y.val≤x.val from hyx))]
    exact (h.along_graph_lower hA hg y x hyx).trans (le_abs_self _)

theorem LocalForwardArcBounds.forward_graph_transform {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    {X : ℝ→Z→ℝ} {Y : ℝ→Z→Z} {r ρ Λ A B d τ : ℝ} {c : Z}
    (h : LocalForwardArcBounds X Y r c ρ Λ A B d)
    (hr : 0<r) (hρ : 0≤ρ) (hA : 0≤A) (hB : 0≤B) (hd : 0≤d) (hτ : 0≤τ)
    (hΛ : 0<Λ) (hP : 0<Λ-A*τ)
    (hSpan : r+A*ρ≤Λ*r)
    (hRoom : B*((r+A*ρ)/Λ)+d*ρ≤ρ)
    (hSlope : (B+d*τ)/(Λ-A*τ)≤τ)
    (hContract : d+(B+d*τ)*(A/(Λ-A*τ))<1) :
    ∃ T : ↥(LocalGraphSpace r c ρ τ) → ↥(LocalGraphSpace r c ρ τ),
      ContractingWith (Real.toNNReal (d+(B+d*τ)*(A/(Λ-A*τ)))) T ∧
      (∀ g u, ∃ x : LocalGraphBase r,
        X x.val (g.val x)=u.val ∧ (T g).val u=Y x.val (g.val x)) ∧
      ∃ g, IsFixedPt T g ∧ (∀ x : LocalGraphBase r, x.val=0 → g.val x=c) ∧
        ∀ f, Tendsto (fun n : ℕ => (T^[n]) f) atTop (𝓝 g) := by
  let I := LocalGraphBase r
  let G := ↥(LocalGraphSpace r c ρ τ)
  let P := Λ-A*τ
  let s := B+d*τ
  let κ := d+s*(A/P)
  have hs : 0≤s := add_nonneg hB (mul_nonneg hd hτ)
  have hκ : 0≤κ := add_nonneg hd (mul_nonneg hs (div_nonneg hA hP.le))
  have hOrd : -r≤r := by linarith only [hr]
  let l : I := ⟨-r,le_rfl,hOrd⟩
  let u : I := ⟨r,hOrd,le_rfl⟩
  let o : I := ⟨0,by linarith only [hr],hr.le⟩
  have hc : c ∈ Metric.closedBall c ρ := by simpa only [Metric.mem_closedBall,dist_self] using hρ
  letI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  letI : CompleteSpace G := (localGraphSpace_closed r c ρ τ).isComplete.completeSpace_coe
  have hEx (g : G) (t : I) : ∃ x : I, X x.val (g.val x)=t.val := by
    have hL := h.x_mono c hc l o (show -r≤(0:ℝ) by linarith only [hr])
    have hU := h.x_mono c hc o u hr.le
    have hLc := (le_abs_self _).trans ((h.x_center l _ (g.property.1 l) _ hc).trans
      (mul_le_mul_of_nonneg_left (g.property.1 l) hA))
    have hUc := (neg_abs_le _).trans' (neg_le_neg ((h.x_center u _ (g.property.1 u) _ hc).trans
      (mul_le_mul_of_nonneg_left (g.property.1 u) hA)))
    dsimp only [l,u,o] at hL hU hLc hUc
    rw [h.x_fixed] at hL hU
    have hLe : X l.val (g.val l)≤ t.val := by
      change X (-r) (g.val l)≤ t.val
      linarith only [hL,hLc,hSpan,t.property.1]
    have hGe : t.val≤ X u.val (g.val u) := by
      change t.val≤ X r (g.val u)
      linarith only [hU,hUc,hSpan,t.property.2]
    exact intermediate_value_univ l u
      (h.x_cont.comp (continuous_subtype_val.prodMk g.val.continuous)) ⟨hLe,hGe⟩
  choose a ha using hEx
  have hRootLip (g : G) (x y : I) : dist (a g x) (a g y)≤dist x y/P := by
    apply (le_div_iff₀ hP).mpr
    have hb := h.along_graph_dist_lower hA g.property (a g x) (a g y)
    rw [ha,ha] at hb
    rw [mul_comm]
    exact hb
  have hRootSize (g : G) (x : I) : |(a g x).val|≤(r+A*ρ)/Λ := by
    have hAρ := (h.x_center (a g x) _ (g.property.1 (a g x)) _ hc).trans
      (mul_le_mul_of_nonneg_left (g.property.1 (a g x)) hA)
    rw [ha] at hAρ
    have hx : |x.val|≤r := abs_le.mpr x.property
    have hBnd : |X (a g x).val c|≤r+A*ρ := by
      have hC := abs_sub (x.val : ℝ) (x.val-X (a g x).val c)
      rw [sub_sub_cancel] at hC
      exact hC.trans (add_le_add hx hAρ)
    have hX : Λ*|(a g x).val|≤ |X (a g x).val c| := by
      by_cases hx₀ : 0≤(a g x).val
      · have hi := h.x_mono c hc o (a g x) hx₀
        dsimp only [o] at hi
        rw [h.x_fixed,sub_zero,sub_zero] at hi
        rw [abs_of_nonneg hx₀]
        exact hi.trans (le_abs_self _)
      · have hi := h.x_mono c hc (a g x) o (le_of_not_ge hx₀)
        dsimp only [o] at hi
        rw [h.x_fixed,zero_sub,zero_sub] at hi
        rw [abs_of_neg (lt_of_not_ge hx₀)]
        exact hi.trans (neg_le_abs _)
    exact (le_div_iff₀ hΛ).mpr (by rw [mul_comm]; exact hX.trans hBnd)
  have hYP (g : G) (x y : I) :
      dist (Y x.val (g.val x)) (Y y.val (g.val y))≤s*dist x y := by
    refine (dist_triangle _ (Y y.val (g.val x)) _).trans ?_
    exact (add_le_add (h.y_horizontal x y _ (g.property.1 x))
      ((h.y_center y _ (g.property.1 x) _ (g.property.1 y)).trans
        (mul_le_mul_of_nonneg_left (g.property.2 x y) hd))).trans_eq (by dsimp [s]; ring)
  have hTyp (g : G) (x y : I) :
      dist (Y (a g x).val (g.val (a g x))) (Y (a g y).val (g.val (a g y)))≤τ*dist x y :=
    (hYP g _ _).trans ((mul_le_mul_of_nonneg_left (hRootLip g x y) hs).trans
      (by
        rw [show s*(dist x y/P)=(s/P)*dist x y by ring]
        exact mul_le_mul_of_nonneg_right hSlope dist_nonneg))
  let T (g : G) : G := ⟨⟨fun x => Y (a g x).val (g.val (a g x)),
    (LipschitzWith.of_dist_le_mul (K:=Real.toNNReal τ) (fun x y => by
      simpa only [Real.coe_toNNReal _ hτ] using hTyp g x y)).continuous⟩,
    ⟨fun x => by
      change dist (Y (a g x).val (g.val (a g x))) c ≤ ρ
      have hYc := h.y_center (a g x) _ (g.property.1 (a g x)) _ hc
      have hYx := h.y_horizontal (a g x) o c hc
      rw [show dist (a g x) o = |(a g x).val| by change |(a g x).val-0|=_; rw [sub_zero],
        show Y o.val c=c from h.y_fixed] at hYx
      exact (dist_triangle _ (Y (a g x).val c) _).trans
        ((add_le_add (hYc.trans (mul_le_mul_of_nonneg_left (g.property.1 (a g x)) hd))
          (hYx.trans (mul_le_mul_of_nonneg_left (hRootSize g x) hB))).trans (by rwa [add_comm])),
      hTyp g⟩⟩
  have hK : ContractingWith (Real.toNNReal κ) T := by
    have hk₁ : Real.toNNReal κ < 1 := by
      simpa only [Real.toNNReal_one] using (Real.toNNReal_lt_toNNReal_iff
        (show (0:ℝ)<1 by norm_num)).mpr hContract
    refine ⟨hk₁,LipschitzWith.of_dist_le_mul fun g f => ?_⟩
    change dist (T g).val (T f).val ≤ (Real.toNNReal κ : ℝ)*dist g.val f.val
    rw [Real.coe_toNNReal _ hκ]
    apply (ContinuousMap.dist_le (mul_nonneg hκ dist_nonneg)).mpr
    intro t
    have hC := h.along_graph_dist_lower hA g.property (a g t) (a f t)
    rw [ha,←ha f t,abs_sub_comm] at hC
    have hCx := ((h.x_center (a f t) _ (g.property.1 _) _ (f.property.1 _)).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist
        (f:=g.val) (g:=f.val) (a f t)) hA))
    have ha' : dist (a g t) (a f t)≤(A/P)*dist g.val f.val := by
      rw [show (A/P)*dist g.val f.val=A*dist g.val f.val/P by ring]
      apply (le_div_iff₀ hP).mpr
      rw [mul_comm]
      exact hC.trans hCx
    change dist (Y (a g t).val (g.val (a g t))) (Y (a f t).val (f.val (a f t)))≤_
    exact (dist_triangle _ (Y (a f t).val (g.val (a f t))) _).trans
      ((add_le_add ((hYP g _ _).trans (mul_le_mul_of_nonneg_left ha' hs))
        ((h.y_center (a f t) _ (g.property.1 _) _ (f.property.1 _)).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist (f:=g.val) (g:=f.val) _) hd))).trans_eq
        (by dsimp [κ]; ring))
  let g₀ : G := ⟨ContinuousMap.const _ c,⟨fun _ => by simpa only [ContinuousMap.const_apply,dist_self] using hρ,
    fun _ _ => by simpa only [ContinuousMap.const_apply,dist_self] using mul_nonneg hτ dist_nonneg⟩⟩
  letI : Nonempty G := ⟨g₀⟩
  have hAnchor (g : G) (hg : g.val o=c) : (T g).val o=c := by
    have hEq : X o.val (g.val o)=0 := by rw [hg]; exact h.x_fixed
    have hRoots : P*dist (a g o) o≤0 := by
      have hL := h.along_graph_dist_lower hA g.property (a g o) o
      rw [ha,hEq,show o.val=0 from rfl,sub_zero,abs_zero] at hL
      exact hL
    have hn : dist (a g o) o≤0 := le_of_not_gt (fun hd' => (mul_pos hP hd').not_ge hRoots)
    have hZero : a g o=o := dist_eq_zero.mp (le_antisymm hn dist_nonneg)
    change Y (a g o).val (g.val (a g o))=c
    rw [hZero,hg]
    exact h.y_fixed
  have hEvery (n : ℕ) : ((T^[n]) g₀).val o=c := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply']; exact hAnchor _ ih
  let g := hK.fixedPoint
  have ht := (((continuous_eval_const o).comp
    (continuous_subtype_val : Continuous (Subtype.val : G→C(I,Z)))).continuousAt.tendsto).comp
    (hK.tendsto_iterate_fixedPoint g₀)
  have hFixed : g.val o=c := tendsto_nhds_unique ht
    (tendsto_const_nhds.congr fun n => (hEvery n).symm)
  refine ⟨T,hK,fun g t => ⟨a g t,ha g t,rfl⟩,g,hK.fixedPoint_isFixedPt,?_,
    fun f => hK.tendsto_iterate_fixedPoint f⟩
  intro x hx
  rw [show x=o from Subtype.ext hx]
  exact hFixed

/-- The fixed graph is a local unstable arc when its horizontal
expansion exceeds one: each point has a genuine backward orbit
in the rectangle tending to the center fixed point. -/
theorem LocalForwardArcBounds.fixed_graph_backward {Z : Type*} [MetricSpace Z]
    {X : ℝ→Z→ℝ} {Y : ℝ→Z→Z} {r ρ Λ A B d τ : ℝ} {c : Z}
    (h : LocalForwardArcBounds X Y r c ρ Λ A B d) (hr : 0<r) (hA : 0≤A)
    (hE : 1<Λ-A*τ) {g : C(LocalGraphBase r,Z)} (hg : g∈LocalGraphSpace r c ρ τ)
    (hCenter : ∀ x : LocalGraphBase r, x.val=0 → g x=c)
    (hMap : ∀ t : LocalGraphBase r, ∃ x : LocalGraphBase r,
      X x.val (g x)=t.val ∧ g t=Y x.val (g x)) :
    ∀ t : LocalGraphBase r, ∃ b : ℕ→LocalGraphBase r,
      b 0=t ∧ (∀ n, X (b (n+1)).val (g (b (n+1)))=(b n).val ∧ g (b n)=Y (b (n+1)).val (g (b (n+1)))) ∧
      Tendsto (fun n => ((b n).val,g (b n))) atTop (𝓝 (0,c)) := by
  let o : LocalGraphBase r := ⟨0,by constructor <;> linarith only [hr]⟩
  let P := Λ-A*τ
  have hP : 0<P := zero_lt_one.trans hE
  choose b hX hY using hMap
  have hbo : b o=o := by
    have hh := h.along_graph_dist_lower hA hg (b o) o
    rw [hX,hCenter o rfl,show o.val=0 from rfl,h.x_fixed,sub_self,abs_zero] at hh
    exact dist_eq_zero.mp (le_antisymm (le_of_not_gt fun hn => (mul_pos hP hn).not_ge hh) dist_nonneg)
  have hD (x : LocalGraphBase r) : dist (b x) o≤P⁻¹*dist x o := by
    have hh := h.along_graph_dist_lower hA hg (b x) (b o)
    rw [hX,hX,hbo] at hh
    change P*dist (b x) o≤dist x o at hh
    have hh' : dist (b x) o≤dist x o/P := (le_div_iff₀ hP).mpr (by rwa [mul_comm])
    simpa only [div_eq_mul_inv,mul_comm] using hh'
  have hIter (t : LocalGraphBase r) (n : ℕ) :
      dist ((b^[n]) t) o≤(P⁻¹)^n*dist t o := by
    induction n with
    | zero => simp only [iterate_zero_apply,pow_zero,one_mul,le_refl]
    | succ n ih =>
      rw [iterate_succ_apply',pow_succ',mul_assoc]
      exact (hD _).trans (mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hP.le))
  intro t
  have hDecay : Tendsto (fun n : ℕ => (P⁻¹)^n*dist t o) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hP.le)
      ((inv_lt_one₀ hP).mpr hE)).mul_const (dist t o)
    rwa [zero_mul] at h
  have ht : Tendsto (fun n : ℕ => (b^[n]) t) atTop (𝓝 o) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (hIter t) hDecay)
  refine ⟨fun n => (b^[n]) t,rfl,fun n => ?_,?_⟩
  · simp only [iterate_succ_apply']
    exact ⟨hX _,hY _⟩
  · have hPair := ((continuous_subtype_val.prodMk g.continuous).continuousAt.tendsto).comp ht
    change Tendsto _ atTop (𝓝 (o.val,g o)) at hPair
    rw [hCenter o rfl] at hPair
    exact hPair

#print axioms localGraphSpace_closed
#print axioms LocalForwardArcBounds.along_graph_lower
#print axioms LocalForwardArcBounds.forward_graph_transform
#print axioms LocalForwardArcBounds.fixed_graph_backward

end
end BasinCrisis
