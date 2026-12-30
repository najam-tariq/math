import Witness.LanfordRealReturn

namespace FeigenbaumTangency
open Set Function
noncomputable section

private theorem smooth_derivative_topJet {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) :
    ContDiff ℝ shapeSmoothOrder (deriv f) := (contDiff_infty_iff_deriv.mp hf).2

private theorem smooth_iterated_topJet {h : ℝ→ℝ} (hh : ContDiff ℝ shapeSmoothOrder h) (j : ℕ) :
    ContDiff ℝ shapeSmoothOrder (iteratedDeriv j h) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hh
  | succ j ih => rw [iteratedDeriv_succ]; exact smooth_derivative_topJet ih

private theorem diff_topJet {h : ℝ→ℝ} (hh : ContDiff ℝ shapeSmoothOrder h) (x : ℝ) :
    DifferentiableAt ℝ h x := hh.differentiable (by simp [shapeSmoothOrder]) x

abbrev RealJetTerm := ℕ × (ℝ→ℝ)

def realJetTermEval (g h : ℝ→ℝ) (c : RealJetTerm) (x : ℝ) : ℝ :=
  c.2 x*iteratedDeriv c.1 h (g x)

def realJetListEval (g h : ℝ→ℝ) : List RealJetTerm → ℝ → ℝ
  | [] => 0
  | c::L => fun x => realJetTermEval g h c x+realJetListEval g h L x

def realJetTermDeriv (g : ℝ→ℝ) (c : RealJetTerm) : List RealJetTerm :=
  [(c.1,deriv c.2),(c.1+1,fun x => c.2 x*deriv g x)]

private theorem realJetListEval_append (g h : ℝ→ℝ) (L K : List RealJetTerm) (x : ℝ) :
    realJetListEval g h (L++K) x=realJetListEval g h L x+realJetListEval g h K x := by
  induction L with
  | nil => simp [realJetListEval]
  | cons c L ih => simp only [List.cons_append,realJetListEval,ih,add_assoc]

private theorem realJetTermEval_smooth {g h : ℝ→ℝ} (hg : ContDiff ℝ shapeSmoothOrder g)
    (hh : ContDiff ℝ shapeSmoothOrder h) (c : RealJetTerm)
    (hc : ContDiff ℝ shapeSmoothOrder c.2) :
    ContDiff ℝ shapeSmoothOrder (realJetTermEval g h c) :=
  hc.mul ((smooth_iterated_topJet hh c.1).comp hg)

private theorem realJetListEval_smooth {g h : ℝ→ℝ} (hg : ContDiff ℝ shapeSmoothOrder g)
    (hh : ContDiff ℝ shapeSmoothOrder h) (L : List RealJetTerm)
    (hL : ∀ c∈L, ContDiff ℝ shapeSmoothOrder c.2) :
    ContDiff ℝ shapeSmoothOrder (realJetListEval g h L) := by
  induction L with
  | nil => exact contDiff_const
  | cons c L ih =>
    exact (realJetTermEval_smooth hg hh c (hL c (by simp))).add
      (ih fun d hd => hL d (List.mem_cons_of_mem _ hd))

private theorem realJetTermEval_deriv {g h : ℝ→ℝ}
    (hg : ContDiff ℝ shapeSmoothOrder g) (hh : ContDiff ℝ shapeSmoothOrder h)
    (c : RealJetTerm) (hc : ContDiff ℝ shapeSmoothOrder c.2) (x : ℝ) :
    deriv (realJetTermEval g h c) x=realJetListEval g h (realJetTermDeriv g c) x := by
  have hJ := ((diff_topJet (smooth_iterated_topJet hh c.1) (g x)).hasDerivAt)
  have hC := HasDerivAt.comp x hJ ((diff_topJet hg x).hasDerivAt)
  have hP := (diff_topJet hc x).hasDerivAt.mul hC
  change deriv (c.2*(iteratedDeriv c.1 h ∘ g)) x=_
  rw [hP.deriv]
  simp only [realJetTermDeriv,realJetListEval,realJetTermEval,Function.comp_apply,Pi.zero_apply,add_zero,iteratedDeriv_succ]
  ring

private theorem realJetListEval_deriv {g h : ℝ→ℝ}
    (hg : ContDiff ℝ shapeSmoothOrder g) (hh : ContDiff ℝ shapeSmoothOrder h)
    (L : List RealJetTerm) (hL : ∀ c∈L, ContDiff ℝ shapeSmoothOrder c.2) (x : ℝ) :
    deriv (realJetListEval g h L) x=realJetListEval g h (L.flatMap (realJetTermDeriv g)) x := by
  induction L with
  | nil => simp [realJetListEval]
  | cons c L ih =>
    have hc := hL c (by simp)
    have hRest : ∀ d∈L, ContDiff ℝ shapeSmoothOrder d.2 :=
      fun d hd => hL d (List.mem_cons_of_mem _ hd)
    change deriv (fun y => realJetTermEval g h c y+realJetListEval g h L y) x=_
    rw [deriv_fun_add (diff_topJet (realJetTermEval_smooth hg hh c hc) x)
      (diff_topJet (realJetListEval_smooth hg hh L hRest) x),
      realJetTermEval_deriv hg hh c hc,ih hRest,List.flatMap_cons,realJetListEval_append]

/-- Separate the term containing the highest derivative of
the test function from the finite list of lower jet terms. -/
theorem weighted_real_pullback_top_jet (g w : ℝ→ℝ)
    (hg : ContDiff ℝ shapeSmoothOrder g) (hw : ContDiff ℝ shapeSmoothOrder w) (n : ℕ) :
    ∃ L : List RealJetTerm,
      (∀ c∈L, c.1<n ∧ ContDiff ℝ shapeSmoothOrder c.2) ∧
      ∀ h : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder h → ∀ x,
        iteratedDeriv n (fun y => w y*h (g y)) x =
          w x*(deriv g x)^n*iteratedDeriv n h (g x)+realJetListEval g h L x := by
  induction n with
  | zero => exact ⟨[],by simp,fun h hh x => by simp [realJetListEval]⟩
  | succ n ih =>
    obtain ⟨L,hL,hEq⟩ := ih
    let A := fun x => w x*(deriv g x)^n
    have hD := smooth_derivative_topJet hg
    have hA : ContDiff ℝ shapeSmoothOrder A := hw.mul (hD.pow n)
    let K : List RealJetTerm := (n,deriv A)::L.flatMap (realJetTermDeriv g)
    have hK : ∀ c∈K, c.1<n+1 ∧ ContDiff ℝ shapeSmoothOrder c.2 := by
      intro c hc
      change c∈(n,deriv A)::L.flatMap (realJetTermDeriv g) at hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨by simp,smooth_derivative_topJet hA⟩
      · obtain ⟨d,hd,he⟩ := List.mem_flatMap.mp hc
        obtain ⟨hOrder,hdS⟩ := hL d hd
        simp [realJetTermDeriv] at he
        rcases he with rfl | rfl
        · exact ⟨Nat.lt_succ_of_lt hOrder,smooth_derivative_topJet hdS⟩
        · exact ⟨by omega,hdS.mul hD⟩
    refine ⟨K,hK,?_⟩
    intro h hh x
    have hEq' : iteratedDeriv n (fun y => w y*h (g y)) =
        fun x => realJetTermEval g h (n,A) x+realJetListEval g h L x :=
      funext (hEq h hh)
    have hS := realJetTermEval_smooth hg hh (n,A) hA
    have hSL := realJetListEval_smooth hg hh L (fun c hc => (hL c hc).2)
    rw [iteratedDeriv_succ,hEq',deriv_fun_add (diff_topJet hS x) (diff_topJet hSL x),
      realJetTermEval_deriv hg hh (n,A) hA x,realJetListEval_deriv hg hh L (fun c hc => (hL c hc).2)]
    simp only [K,realJetTermDeriv,realJetListEval,realJetTermEval,Pi.zero_apply,add_zero,A,pow_succ]
    ring

/-- The lower terms of the pullback split are controlled
uniformly on a compact source by the lower jet of the test
function on the target. -/
theorem realJetListEval_lower_bound {g : ℝ→ℝ} {I J : Set ℝ}
    (hI : IsCompact I) (hMap : MapsTo g I J) (n : ℕ) (L : List RealJetTerm)
    (hL : ∀ c∈L, c.1≤n ∧ ContDiff ℝ shapeSmoothOrder c.2) :
    ∃ D≥0, ∀ h : ℝ→ℝ, ∀ E≥0, FiniteJetBound n h J E →
      ∀ x∈I, |realJetListEval g h L x|≤D*E := by
  induction L with
  | nil => exact ⟨0,le_rfl,fun h E hE htest x hx => by simp [realJetListEval]⟩
  | cons c L ih =>
    obtain ⟨hj,hSmooth⟩ := hL c (by simp)
    obtain ⟨D,hD,hDb⟩ := ih (fun d hd => hL d (List.mem_cons_of_mem _ hd))
    obtain ⟨A,hA,hAb⟩ := exists_finite_jet_bound hSmooth 0 hI
    refine ⟨A+D,by linarith only [hA,hD],fun h E hE htest x hx => ?_⟩
    have hAg : |c.2 x|≤A := by
      simpa only [iteratedDeriv_zero] using hAb 0 le_rfl x hx
    simp only [realJetListEval,realJetTermEval]
    calc
      _ ≤ |c.2 x*iteratedDeriv c.1 h (g x)|+|realJetListEval g h L x| := abs_add_le _ _
      _ ≤ A*E+D*E := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul hAg (htest c.1 hj (g x) (hMap hx))
          (abs_nonneg _) (by linarith only [hA])) (hDb h E hE htest x hx)
      _ = _ := by ring

theorem weighted_pullback_fourth_low_order_bound (g w : ℝ→ℝ)
    (hg : ContDiff ℝ shapeSmoothOrder g) (hw : ContDiff ℝ shapeSmoothOrder w)
    {I J : Set ℝ} (hI : IsCompact I) (hMap : MapsTo g I J) :
    ∃ D≥0, ∀ h : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder h →
      ∀ E≥0, FiniteJetBound 3 h J E →
      ∀ x∈I, |iteratedDeriv 4 (fun y => w y*h (g y)) x-
        w x*(deriv g x)^4*iteratedDeriv 4 h (g x)|≤D*E := by
  obtain ⟨L,hL,hEq⟩ := weighted_real_pullback_top_jet g w hg hw 4
  obtain ⟨D,hD,hB⟩ := realJetListEval_lower_bound hI hMap 3 L
    (fun c hc => ⟨by have h := (hL c hc).1; omega,(hL c hc).2⟩)
  refine ⟨D,hD,fun h hh E hE htest x hx => ?_⟩
  rw [hEq h hh x,add_sub_cancel_left]
  exact hB h E hE htest x hx

#print axioms weighted_real_pullback_top_jet
#print axioms weighted_pullback_fourth_low_order_bound

end
end FeigenbaumTangency
