import Witness.DyadicCantorDynamics

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology Polynomial
noncomputable section

/-- The actual inverse coding branch, selected on the positive
old interval and restricted to the scaled physical interval. -/
def feigenbaumCodingBranch (F : ℝ → ℝ) (a : ℝ) (x : ℝ) : ℝ :=
  invFunOn F (Icc 0 1) (-a*x)

/-- The invariant set is the nested union of the actual
time bands of the old map, rather than a supplied set. -/
def realFeigenbaumCantor (F : ℝ → ℝ) (a : ℝ) : Set ℝ :=
  dyadicCantor F (fun x => -a*x) (Icc (-a) 1)

/-- The real fixed equation produces the actual two-branch
band system used to define the invariant set. -/
theorem TangencyRightBranch.dyadicBranchData_of_fixed_equation
    {F ψ W U : ℝ → ℝ} {a : ℝ}
    (R : TangencyRightBranch F ψ a) (C : SquarePushforwardChart F ψ W U (-a) 1)
    (hFa : a < F a) (hFixed : ∀ x∈Icc (-a) 1, F (F (-a*x))= -a*F x) :
    DyadicBranchData F (fun x => -a*x) (ψ ∘ (fun x => -a*x)) (Icc (-a) 1) := by
  let I := Icc (-a) 1
  let S := fun x : ℝ => -a*x
  let V := ψ ∘ S
  have ha := R.scale_pos
  have ha₁ := R.scale_lt_one
  have hI : I ⊆ Icc (-1:ℝ) 1 := fun x hx => ⟨by linarith only [ha₁,hx.1],hx.2⟩
  obtain ⟨hSa,hVa,hFU,hFS⟩ := R.symbolic_branches_of_fixed_equation C hFa hFixed
  have hS : MapsTo S I I := hSa.mono_right (scale_branch_maps ha ha₁).2
  have hVMap : MapsTo V I I :=
    hVa.mono_right (fun x hx => ⟨by linarith only [ha,hFa,hx.1],hx.2⟩)
  have hFMaps : MapsTo F I I := C.old_mapsTo.mono_left hI
  have hOnto : F '' I=I := by
    apply subset_antisymm hFMaps.image_subset
    intro x hx
    have hh := R.inverse_data x hx
    exact ⟨ψ x,⟨by linarith only [ha,hh.1.1],hh.1.2⟩,hh.2⟩
  have hSInj : Injective S := fun x y h => mul_left_cancel₀ (neg_ne_zero.mpr ha.ne') h
  have hVInj : InjOn V I := by
    intro x hx y hy he
    have hFx : F (V x)=S x := hFU hx
    have hFy : F (V y)=S y := hFU hy
    exact hSInj (hFx.symm.trans ((congrArg F he).trans hFy))
  have hSep : Disjoint (S '' I) (V '' I) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    have hLow : F a ≤ V v := (hVa hv).1
    have hHigh := (hSa hu).2
    rw [he] at hLow
    have ha2 : a^2<a := by nlinarith only [mul_pos ha (sub_pos.mpr ha₁)]
    exact (not_lt_of_ge hLow) (hHigh.trans_lt (ha2.trans hFa))
  exact ⟨hOnto,hS,hVMap,hFixed,fun x hx => hFS hx,hSInj.injOn,hVInj,hSep⟩

/-- The exact branch equations and a uniform contraction
bound for the inverse coding branch imply all the real
Cantor orbit inputs used in the normal-support argument. -/
theorem TangencyRightBranch.cantorOrbitData_of_fixed_equation
    {F ψ W U : ℝ → ℝ} {a κ : ℝ}
    (R : TangencyRightBranch F ψ a) (C : SquarePushforwardChart F ψ W U (-a) 1)
    (hFa : a < F a)
    (hFixed : ∀ x∈Icc (-a) 1, F (F (-a*x))= -a*F x)
    (hκ : 0≤κ) (hκ₁ : κ<1)
    (hV : ∀ x∈Icc (-a) 1, ∀ y∈Icc (-a) 1,
      dist (feigenbaumCodingBranch F a x) (feigenbaumCodingBranch F a y) ≤ κ*dist x y) :
    Nonempty (FeigenbaumCantorOrbitData F a (realFeigenbaumCantor F a)) := by
  let I := Icc (-a) 1
  let S := fun x : ℝ => -a*x
  let V := ψ ∘ S
  let K := realFeigenbaumCantor F a
  have ha := R.scale_pos
  have ha₁ := R.scale_lt_one
  have hI : I ⊆ Icc (-1:ℝ) 1 := fun x hx => ⟨by linarith only [ha₁,hx.1],hx.2⟩
  obtain ⟨_,hVa,_,_⟩ := R.symbolic_branches_of_fixed_equation C hFa hFixed
  let D : DyadicBranchData F S V I := R.dyadicBranchData_of_fixed_equation C hFa hFixed
  have hS := D.scale
  have hFMaps := D.mapF
  have hSInj : Injective S := fun x y h => mul_left_cancel₀ (neg_ne_zero.mpr ha.ne') h
  have hVcanonical (x : ℝ) (hx : x∈I) : feigenbaumCodingBranch F a x = V x := by
    have hh := R.inverse_data (S x) (hS hx)
    let y := ψ (S x)
    change invFunOn F (Icc 0 1) (S x)=y
    have hfy : F y=S x := hh.2
    rw [←hfy]
    exact R.decreasing.injOn.leftInvOn_invFunOn hh.1
  let η := max a κ
  have hη : 0≤η := hκ.trans (le_max_right _ _)
  have hη₁ : η<1 := max_lt ha₁ hκ₁
  have hDist (x : ℝ) (hx : x∈I) (y : ℝ) (hy : y∈I) : dist x y≤2 := by
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith only [ha₁,hx.1,hy.2],by linarith only [ha₁,hx.2,hy.1]⟩
  have hSC (x : ℝ) (_ : x∈I) (y : ℝ) (_ : y∈I) : dist (S x) (S y)≤η*dist x y := by
    rw [Real.dist_eq,show S x - S y = (-a)*(x-y) by dsimp [S]; ring,
      abs_mul,abs_neg,abs_of_pos ha,←Real.dist_eq]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (dist_nonneg)
  have hVC (x : ℝ) (hx : x∈I) (y : ℝ) (hy : y∈I) : dist (V x) (V y)≤η*dist x y := by
    rw [←hVcanonical x hx,←hVcanonical y hy]
    exact (hV x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  have hFc := R.smoothF.continuous
  have hSc : Continuous S := continuous_const.mul continuous_id
  obtain ⟨T,hT,hForward,hBackward⟩ :=
    D.cantor_dense_half_orbits isCompact_Icc hFc hSc hη hη₁ hDist hSC hVC
  have h0I : (0:ℝ)∈I := ⟨neg_nonpos.mpr ha.le,zero_le_one⟩
  have h0 : (0:ℝ)∈K := by
    apply mem_iInter.mpr
    intro n
    refine mem_dyadicBands.mpr ⟨0,by positivity,?_⟩
    have hh : (S^[n]) 0=0 := iterate_fixed (f:=S) (x:=0) (mul_zero _) _
    exact ⟨0,⟨0,h0I,hh⟩,rfl⟩
  have h1 : (1:ℝ)∈K := by simpa only [R.critical_value] using D.cantor_mapF h0
  have hIabs {x : ℝ} (hx : x∈I) : |x|≤1 := abs_le.mpr (hI hx)
  have hNoUpper {x : ℝ} (hx : x∈V '' K) (hNeg : -x∈K) : False := by
    obtain ⟨y,hy,rfl⟩ := hx
    have hl := (hVa (D.cantor_subset hy)).1
    have hr := (D.cantor_subset hNeg).1
    linarith only [hl,hr,hFa]
  have hDesc {x : ℝ} (hx : x∈K) (hNeg : -x∈K) :
      ∃ y∈K, -y∈K ∧ S y=x := by
    have hxS : x∈S '' K := by
      have hh : x∈S '' K ∪ V '' K := D.cantor_split ▸ hx
      exact hh.elim id (fun h => (hNoUpper h hNeg).elim)
    have hnS : -x∈S '' K := by
      have hh : -x∈S '' K ∪ V '' K := D.cantor_split ▸ hNeg
      exact hh.elim id (fun h => (hNoUpper h (by simpa only [neg_neg] using hx)).elim)
    obtain ⟨y,hy,he⟩ := hxS
    obtain ⟨z,hz,hze⟩ := hnS
    have hzy : z= -y := by
      apply hSInj
      rw [hze,←he]
      dsimp [S]
      ring
    exact ⟨y,hy,hzy ▸ hz,he⟩
  have hPairBound (n : ℕ) (x : ℝ) (hx : x∈K) (hNeg : -x∈K) : |x|≤a^n := by
    induction n generalizing x with
    | zero => simpa only [pow_zero] using hIabs (D.cantor_subset hx)
    | succ n ih =>
      obtain ⟨y,hy,hn,he⟩ := hDesc hx hNeg
      rw [←he,show S y = (-a)*y from rfl,abs_mul,abs_neg,abs_of_pos ha,pow_succ]
      exact (mul_le_mul_of_nonneg_left (ih y hy hn) ha.le).trans_eq (mul_comm _ _)
  have hRefl (x : ℝ) (hx : x∈K) (hNeg : -x∈K) : x=0 :=
    abs_eq_zero.mp (le_antisymm
      (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha₁) (fun n => hPairBound n x hx hNeg))
      (abs_nonneg _))
  have hNoPer := (critical_dyadic_orbit_of_fixed_equation ha ha₁ hFMaps R.critical_value hFixed).2
  have hIter (x : K) (n : ℕ) : (((⇑T)^[n]) x:ℝ)=(F^[n]) x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',hT,ih]
  have hAperiodic (d : ℕ) (hd : 0<d) :
      ((⇑T)^[d]) (⟨0,h0⟩ : K)≠⟨0,h0⟩ := by
    intro he
    have ht := hIter ⟨0,h0⟩ d
    rw [he] at ht
    exact hNoPer d hd ht.symm
  exact ⟨⟨dyadic_cantor_closed isCompact_Icc hFc hSc,D.cantor_subset,h0,h1,D.cantor_mapS,T,hT,
    hRefl,hAperiodic,hForward,hBackward⟩⟩

/-- The signed analytic family now takes the fixed equation
and inverse-branch contraction in lieu of any supplied
Cantor set, orbit classification, or density hypothesis. -/
theorem exists_analytic_quadratic_family_of_fixed_equation
    {F : ℝ → ℝ} {a κ : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hF : ContDiff ℝ shapeSmoothOrder F) (hFA : AnalyticOnNhd ℝ F (Icc 0 1))
    (hEven : Function.Even F) (hF0 : F 0 = 1) (hF1 : F 1 = -a) (hFa : a < F a)
    (hMax : deriv (deriv F) 0 < 0) (hDown : ∀ x ∈ Ioc 0 1, deriv F x < 0)
    (hFixed : ∀ x∈Icc (-a) 1, F (F (-a*x))= -a*F x)
    (hκ : 0≤κ) (hκ₁ : κ<1)
    (hV : ∀ x∈Icc (-a) 1, ∀ y∈Icc (-a) 1,
      dist (feigenbaumCodingBranch F a x) (feigenbaumCodingBranch F a y) ≤ κ*dist x y)
    {L : (ℝ → ℝ) →ₗ[ℝ] ℝ} {r : ℕ}
    (N : FeigenbaumMapNormalData F (realFeigenbaumCantor F a) L r)
    {d : ℝ} (hd : d≠0) :
    ∃ W ψ U : ℝ → ℝ, SquarePushforwardChart F ψ W U (-a) 1 ∧ TangencyRightBranch F ψ a ∧
      ∃ (p : ℝ[X]) (b P : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ),
        let v := fun x => p.eval x
        PositiveOddDirection F ψ (Icc (-a) 1) v b ∧ AnalyticOnNhd ℝ b (Icc (-a) 1) ∧
        PositiveVelocityFlow (v-b) (-a) 1 P Φ ∧ AnalyticQuadraticConjugateData F v b Φ ∧
        0 < d*L (fun x => deriv (deriv (fun t => oddQuadraticConjugate F v Φ t x)) 0) := by
  obtain ⟨W,ψ,U,C,R⟩ := square_chart_from_analytic_branch ha ha₁ hF hFA hEven hF0 hF1 hMax hDown
  obtain ⟨D⟩ := R.cantorOrbitData_of_fixed_equation C hFa hFixed hκ hκ₁ hV
  exact exists_analytic_quadratic_family_of_map_normal ha ha₁ hF hFA hEven hF0 hF1 hFa hMax hDown N D hd

#print axioms TangencyRightBranch.dyadicBranchData_of_fixed_equation
#print axioms TangencyRightBranch.cantorOrbitData_of_fixed_equation
#print axioms exists_analytic_quadratic_family_of_fixed_equation

end
end FeigenbaumTangency
