import NT.DiscreteGeometry.MixedPackings.PeriodicLocalIsolation

open Set Finset Filter Real
open scoped Matrix Matrix.Norms.Elementwise Topology BigOperators

namespace TSStack
noncomputable section

def Strain.ofMatrix (M : Mat4) : Strain :=
  ⟨fun i j => M i.castSucc j.castSucc,fun i => M i.castSucc (Fin.last 3),
    fun i => M (Fin.last 3) i.castSucc,M (Fin.last 3) (Fin.last 3)⟩

theorem Strain.ofMatrix_trace (M : Mat4) : (Strain.ofMatrix M).trace=Matrix.trace M := by
  simp only [Strain.trace,trace3,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_castSucc]
  rfl

def Strain.action (A : Strain) (p : Point) : Point :=
  (A.hh.mulVec p.1+p.2 • A.hv,dot3 A.vh p.1+A.vv*p.2)

theorem dot3_comm (p q : R3) : dot3 p q=dot3 q p := by
  simp [dot3,mul_comm]

theorem dot4_add_right (p q r : Point) : dot4 p (q+r)=dot4 p q+dot4 p r := by
  change dot3 p.1 (q.1+r.1)+p.2*(q.2+r.2)=_
  rw [dot3_add_right]
  unfold dot4
  ring

theorem action_dot (A : Strain) (w : R3) (h : ℝ) :
    dot4 (w,h) (A.action (w,h))=A.edgeForm w h := by
  change dot3 w (A.hh.mulVec w+h • A.hv)+h*(dot3 A.vh w+A.vv*h)=_
  rw [dot3_add_right,dot3_smul_right,dot3_comm A.vh w,Strain.edgeForm,dot3_add_right,quad3]
  ring

theorem action_smul_matrix (M : Mat4) (p : Point) (t : ℝ) :
    (Strain.ofMatrix (t • M)).action p=t • (Strain.ofMatrix M).action p := by
  refine Prod.ext ?_ ?_
  · funext i
    change (∑ j : Fin 3, (t*M i.castSucc j.castSucc)*p.1 j) +
      p.2*(t*M i.castSucc (Fin.last 3)) =
        t*((∑ j : Fin 3, M i.castSucc j.castSucc*p.1 j)+p.2*M i.castSucc (Fin.last 3))
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    ring
  · change (∑ j : Fin 3, (t*M (Fin.last 3) j.castSucc)*p.1 j) +
      (t*M (Fin.last 3) (Fin.last 3))*p.2 =
        t*((∑ j : Fin 3, M (Fin.last 3) j.castSucc*p.1 j)+M (Fin.last 3) (Fin.last 3)*p.2)
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    ring

@[fun_prop] theorem action_matrix_continuous (p : Point) :
    Continuous (fun M : Mat4 => (Strain.ofMatrix M).action p) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    change Continuous (fun M : Mat4 => (∑ j : Fin 3, M i.castSucc j.castSucc*p.1 j)+
      p.2*M i.castSucc (Fin.last 3))
    fun_prop
  · change Continuous (fun M : Mat4 => (∑ j : Fin 3, M (Fin.last 3) j.castSucc*p.1 j)+
      M (Fin.last 3) (Fin.last 3)*p.2)
    fun_prop

theorem symmetric_eq_zero_of_strain_skew (M : Mat4) (hs : Mᵀ=M)
    (h₁ : ∀ i j, (Strain.ofMatrix M).hh i j+(Strain.ofMatrix M).hh j i=0)
    (h₂ : (Strain.ofMatrix M).hv+(Strain.ofMatrix M).vh=0)
    (h₃ : (Strain.ofMatrix M).vv=0) : M=0 := by
  have hm (i j : Fin 4) : M j i=M i j := congrFun (congrFun hs i) j
  ext i j
  refine Fin.lastCases ?_ (fun a => ?_) i
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · exact h₃
    · have h := congrFun h₂ b
      change M b.castSucc (Fin.last 3)+M (Fin.last 3) b.castSucc=0 at h
      rw [hm (Fin.last 3) b.castSucc] at h
      change M (Fin.last 3) b.castSucc=0
      linarith only [h]
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · have h := congrFun h₂ a
      change M a.castSucc (Fin.last 3)+M (Fin.last 3) a.castSucc=0 at h
      rw [hm a.castSucc (Fin.last 3)] at h
      change M a.castSucc (Fin.last 3)=0
      linarith only [h]
    · have h := h₁ a b
      change M a.castSucc b.castSucc+M b.castSucc a.castSucc=0 at h
      rw [hm a.castSucc b.castSucc] at h
      change M a.castSucc b.castSucc=0
      linarith only [h]

namespace PeriodicCell

variable {K G : Type*} [Fintype K] [Nonempty K] [Fintype G] [AddCommGroup G]
  (P : PeriodicCell K G)

inductive Edge where
  | horizontal (i : K) (x : G) (w : Z3) (hw : w∈horizontalRoots)
  | upward (i : K) (x : G) (z : (P.gap i).Step)

def edgeBase : P.Edge → Point
  | .horizontal _ _ w _ => (asReal w,0)
  | .upward i _ z => ((P.gap i).horizontalOffset ((P.gap i).stepAt z),(P.gap i).height)

abbrev Configuration (K G : Type*) := Mat4 × (K→G→Point)

def edgeChange (e : P.Edge) (u : Configuration K G) : Point :=
  (Strain.ofMatrix u.1).action (P.edgeBase e) +
    match e with
    | .horizontal i x w hw => u.2 i (P.horizontalTarget x w hw)-u.2 i x
    | .upward i x z => u.2 (P.next i) (P.upwardTarget i x z)-u.2 i x

theorem edgeChange_continuous (e : P.Edge) :
    Continuous (P.edgeChange e : Configuration K G→Point) := by
  cases e with
  | horizontal i x w hw =>
    change Continuous (fun u : Configuration K G =>
      (Strain.ofMatrix u.1).action (asReal w,0)+(u.2 i (P.horizontalTarget x w hw)-u.2 i x))
    exact ((action_matrix_continuous (asReal w,0)).comp continuous_fst).add (by fun_prop)
  | upward i x z =>
    change Continuous (fun u : Configuration K G =>
      (Strain.ofMatrix u.1).action ((P.gap i).horizontalOffset ((P.gap i).stepAt z),(P.gap i).height)+
      (u.2 (P.next i) (P.upwardTarget i x z)-u.2 i x))
    exact ((action_matrix_continuous _).comp continuous_fst).add (by fun_prop)

theorem edgeChange_smul (e : P.Edge) (t : ℝ) (u : Configuration K G) :
    P.edgeChange e (t • u)=t • P.edgeChange e u := by
  cases e with
  | horizontal i x w hw =>
    change (Strain.ofMatrix (t • u.1)).action (asReal w,0)+
      (t • u.2 i (P.horizontalTarget x w hw)-t • u.2 i x)=
      t • ((Strain.ofMatrix u.1).action (asReal w,0)+(u.2 i (P.horizontalTarget x w hw)-u.2 i x))
    rw [action_smul_matrix,smul_add,smul_sub]
  | upward i x z =>
    let w := (P.gap i).horizontalOffset ((P.gap i).stepAt z)
    let h := (P.gap i).height
    change (Strain.ofMatrix (t • u.1)).action (w,h)+
      (t • u.2 (P.next i) (P.upwardTarget i x z)-t • u.2 i x)=
      t • ((Strain.ofMatrix u.1).action (w,h)+(u.2 (P.next i) (P.upwardTarget i x z)-u.2 i x))
    rw [action_smul_matrix,smul_add,smul_sub]

def SymmetricGauge (i₀ : K) (x₀ : G) : Set (Configuration K G) :=
  {u | u.1ᵀ=u.1 ∧ u.2 i₀ x₀=0}

theorem symmetricGauge_closed (i₀ : K) (x₀ : G) : IsClosed (SymmetricGauge i₀ x₀) := by
  change IsClosed ({u : Configuration K G | u.1ᵀ=u.1}∩{u : Configuration K G | u.2 i₀ x₀=0})
  exact (isClosed_eq (by fun_prop) continuous_fst).inter (isClosed_eq (by fun_prop) continuous_const)

theorem symmetricGauge_smul (i₀ : K) (x₀ : G) (t : ℝ) {u : Configuration K G}
    (hu : u∈SymmetricGauge i₀ x₀) : t • u∈SymmetricGauge i₀ x₀ := by
  have h := hu.1
  have hv := hu.2
  change (t • u.1)ᵀ=t • u.1 ∧ t • u.2 i₀ x₀=0
  rw [Matrix.transpose_smul,h,hv,smul_zero]
  exact ⟨rfl,rfl⟩

theorem symmetricGauge_firstOrder (i₀ : K) (x₀ : G) (u : Configuration K G)
    (hu : u∈SymmetricGauge i₀ x₀) (hT : Matrix.trace u.1≤0)
    (hEdges : ∀ e, 0≤dot4 (P.edgeBase e) (P.edgeChange e u)) : u=0 := by
  let A := Strain.ofMatrix u.1
  let v := u.2
  have hf : P.FirstOrderFeasible A v := by
    refine ⟨?_,?_,(Strain.ofMatrix_trace u.1).symm ▸ hT⟩
    · intro i x w hw
      have h := hEdges (.horizontal i x w hw)
      change 0≤dot4 (asReal w,0) (A.action (asReal w,0)+(v i (P.horizontalTarget x w hw)-v i x)) at h
      rw [dot4_add_right,action_dot,Strain.edgeForm] at h
      simpa only [hGain,zero_mul,zero_pow (by decide : 2≠0),add_zero] using h
    · intro i x z
      let w := (P.gap i).horizontalOffset ((P.gap i).stepAt z)
      let h := (P.gap i).height
      have hv := hEdges (.upward i x z)
      change 0≤dot4 (w,h) (A.action (w,h)+(v (P.next i) (P.upwardTarget i x z)-v i x)) at hv
      rwa [dot4_add_right,action_dot] at hv
  obtain ⟨hB,hC,hV,b,hb⟩ := P.periodic_infinitesimal_rigid hf
  have hm := symmetric_eq_zero_of_strain_skew u.1 hu.1 hB hC hV
  have hz : b=0 := (hb i₀ x₀).symm.trans hu.2
  exact Prod.ext hm (funext fun i => funext fun x => (hb i x).trans hz)

/-- The actual nonlinear contact constraints and determinant constraint
isolate the periodic packing after imposing the symmetric affine gauge
and fixing one translation. All quotient sites may relax. -/
theorem periodic_nonlinear_isolation_in_symmetric_gauge (i₀ : K) (x₀ : G) :
    ∃ δ>0, ∀ u∈SymmetricGauge i₀ x₀, ‖u‖<δ →
      Matrix.det (1+u.1)≤1 →
      (∀ e : P.Edge, distSq 0 (P.edgeBase e)≤distSq 0 (P.edgeBase e+P.edgeChange e u)) → u=0 :=
  local_isolation_of_strain_kernel (SymmetricGauge i₀ x₀) (symmetricGauge_closed i₀ x₀)
    (fun t u hu => symmetricGauge_smul i₀ x₀ t hu) Prod.fst continuous_fst
    (fun _ _ => rfl) P.edgeBase P.edgeChange P.edgeChange_continuous P.edgeChange_smul
    (fun u => P.symmetricGauge_firstOrder i₀ x₀ u)

#print axioms periodic_nonlinear_isolation_in_symmetric_gauge

end PeriodicCell
end
end TSStack
