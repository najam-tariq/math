import NT.DynamicalSystems.BasinCrisis.FullFeedbackPostcritical

namespace BasinCrisis

open Set Function MeasureTheory Filter
open scoped Topology

noncomputable section

/-- The present is coordinate zero. Coordinates older than the
initial state repeat that state; every finite compatibility
relation is exact once that part of the history has been grown. -/
def pastRecord {X : Type*} (F : X→X) (x : X) (n : ℕ) : ℕ→X :=
  fun i => (F^[n-i]) x

def appendPresent {X : Type*} (F : X→X) (p : ℕ→X) : ℕ→X
  | 0 => F (p 0)
  | i+1 => p i

theorem appendPresent_continuous {X : Type*} [TopologicalSpace X] {F : X→X}
    (hF : Continuous F) : Continuous (appendPresent F) := by
  apply continuous_pi
  intro i
  cases i with
  | zero => exact hF.comp (continuous_apply 0)
  | succ i => exact continuous_apply i

theorem pastRecord_append {X : Type*} (F : X→X) (x : X) (n : ℕ) :
    appendPresent F (pastRecord F x n)=pastRecord F x (n+1) := by
  funext i
  cases i with
  | zero => simpa only [appendPresent,pastRecord,Nat.sub_zero] using (iterate_succ_apply' F n x).symm
  | succ i => simp only [appendPresent,pastRecord,Nat.succ_eq_add_one,Nat.add_sub_add_right]

theorem pastRecord_consistent {X : Type*} (F : X→X) (x : X) {i n : ℕ} (h : i<n) :
    F (pastRecord F x n (i+1))=pastRecord F x n i := by
  unfold pastRecord
  rw [show n-i=(n-(i+1))+1 by omega,iterate_succ_apply']

theorem liftProjection_dist_le (a b : LiftState) : dist (liftProjection a) (liftProjection b)≤dist a b := by
  have h (x y : ℝ) : dist (x:Circle) (y:Circle)≤dist x y := by
    rw [dist_eq_norm,dist_eq_norm,←AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  simp only [liftProjection,Prod.dist_eq]
  exact max_le_max (h _ _) (max_le_max (h _ _) le_rfl)

/-- Points on a single projected plaque are exponentially close
when followed backward, measured in the horizontal coordinate
of the present plaque. The constant also handles the padded
part of a finite history. -/
theorem coupled_past_dist {F : LiftState→LiftState} (hF : ContDiff ℝ 2 F)
    {K : Set LiftState} {Λ A B H : ℝ} (D : HorizontalConeJetBounds F K Λ A B H)
    (z : ℝ×ℝ) (hK : ∀ n t, (F^[n]) (t,z)∈K) (n i : ℕ) (u v : ℝ) :
    dist (liftProjection (pastRecord F (u,z) n i)) (liftProjection (pastRecord F (v,z) n i))≤
      (Λ⁻¹)^min i n*|((F^[n]) (u,z)).1-((F^[n]) (v,z)).1| := by
  let g (r : ℕ) (t : ℝ) := (((F^[r]) (t,z))).1
  obtain ⟨J,L,hL,h₀,hg,hStep,hJ,hLog⟩ := lifted_horizontal_jacobian F hF D z hK
  obtain ⟨hD,_⟩ := horizontal_iterate_log_distortion g J D.expander hL h₀ hg hStep hJ hLog
  have hΛ : 0<Λ := zero_lt_one.trans D.expander
  have hP (r : ℕ) (t : ℝ) : 0<deriv (g r) t := (pow_pos hΛ r).trans_le (hD r t)
  have hWidth (r : ℕ) : Λ*|g r u-g r v|≤|g (r+1) u-g (r+1) v| :=
    horizontal_next_width (g r) (g (r+1)) (hg r) (hg (r+1)) (hP r) (hP (r+1))
      (fun t => by rw [hStep]; exact mul_le_mul_of_nonneg_right (hJ r t) (hP r t).le) u v
  have hIter (r k : ℕ) : Λ^k*|g r u-g r v|≤|g (r+k) u-g (r+k) v| := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc,Nat.add_succ]
      exact (mul_le_mul_of_nonneg_left ih hΛ.le).trans (hWidth (r+k))
  have hBack := hIter (n-i) (min i n)
  have he : n-i+min i n=n := by omega
  rw [he] at hBack
  have hBack' : |g (n-i) u-g (n-i) v|≤(Λ⁻¹)^min i n*|g n u-g n v| := by
    rw [inv_pow,←div_eq_inv_mul]
    exact (le_div_iff₀ (pow_pos hΛ _)).mpr (by simpa only [mul_comm] using hBack)
  exact (liftProjection_dist_le _ _).trans
    ((lifted_orbit_distance_le_horizontal F hF D z hK (n-i) u v).trans hBack')

/-- The compact family for one past coordinate of a plaque. -/
abbrev UnitLipPlaque (I X : Type*) [PseudoMetricSpace I] [PseudoMetricSpace X] :=
  {g : C(I,X) // LipschitzWith 1 g}

instance unitLipPlaque_compact {I X : Type*} [PseudoMetricSpace I] [MetricSpace X] [CompactSpace X] :
    CompactSpace (UnitLipPlaque I X) := by
  let S : Set C(I,X) := {g | LipschitzWith 1 g}
  let T : Set (I→X) := {g | LipschitzWith 1 g}
  have hT : IsCompact T := (isClosed_setOf_lipschitzWith 1).isCompact
  have he : ContinuousMap.toFun '' S=T := by
    ext g
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp
    · intro hg
      change LipschitzWith 1 g at hg
      exact ⟨⟨g,hg.continuous⟩,hg,rfl⟩
  apply isCompact_iff_compactSpace.mp
  have hSE : Equicontinuous (fun p : S => ((p:C(I,X)):I→X)) :=
    (LipschitzWith.uniformEquicontinuous _ 1 (fun p : S => p.property)).equicontinuous
  exact ArzelaAscoli.isCompact_of_equicontinuous S (he.symm ▸ hT) hSE

abbrev PlaqueInterval := ↥(Icc (0:ℝ) 1)

/-- Use the actual inverse of the present horizontal coordinate
on a full unit piece to record all past states over a common
horizontal parameter. No inverse of the physical map is assumed. -/
theorem coupled_unit_history_plaque (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L)
    (F : State→State) (hLift : Semiconj liftProjection L F)
    (lo hi : ℝ) {Λ A B H : ℝ}
    (D : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    (z : ℝ×ℝ) (hK : ∀ n t, (L^[n]) (t,z)∈liftProjection ⁻¹' physicalWindow lo hi)
    (n : ℕ) (j : ℤ) (inv : ℝ→ℝ)
    (hInv : ∀ t, ((L^[n]) (inv t,z)).1=t) :
    ∃ Γ : ℕ→UnitLipPlaque PlaqueInterval (physicalWindow lo hi),
      (∀ i t, ((((Γ i).1 t) : physicalWindow lo hi) : State) =
        liftProjection (pastRecord L (inv ((j:ℝ)+(t:ℝ)),z) n i)) ∧
      (∀ t : PlaqueInterval, ((((Γ 0).1 t) : physicalWindow lo hi) : State).1=((t:ℝ):Circle)) ∧
      (∀ i < n, ∀ t : PlaqueInterval,
        F ((((Γ (i+1)).1 t) : physicalWindow lo hi) : State) = (((Γ i).1 t) : State)) ∧
      ∀ i (s t : PlaqueInterval),
        dist ((Γ i).1 s) ((Γ i).1 t) ≤ (Λ⁻¹)^min i n*dist s t := by
  let P (i : ℕ) (t : PlaqueInterval) : physicalWindow lo hi :=
    ⟨liftProjection (pastRecord L (inv ((j:ℝ)+(t:ℝ)),z) n i),hK _ _⟩
  have hP (i : ℕ) (s t : PlaqueInterval) :
      dist (P i s) (P i t) ≤ (Λ⁻¹)^min i n*dist s t := by
    have h := coupled_past_dist hL D z hK n i (inv ((j:ℝ)+(s:ℝ))) (inv ((j:ℝ)+(t:ℝ)))
    rw [hInv,hInv,add_sub_add_left_eq_sub] at h
    change _ ≤ _*dist (s:ℝ) (t:ℝ)
    rwa [Real.dist_eq]
  have hLip (i : ℕ) : LipschitzWith 1 (P i) := by
    refine LipschitzWith.of_dist_le_mul fun s t => (hP i s t).trans ?_
    have hΛ : 0 < Λ := zero_lt_one.trans D.expander
    have h := pow_le_one₀ (inv_nonneg.mpr hΛ.le) ((inv_lt_one₀ hΛ).mpr D.expander).le (n:=min i n)
    simpa only [NNReal.coe_one] using mul_le_mul_of_nonneg_right h (dist_nonneg (x:=s) (y:=t))
  let Γ (i : ℕ) : UnitLipPlaque PlaqueInterval (physicalWindow lo hi) :=
    ⟨⟨P i,(hLip i).continuous⟩,hLip i⟩
  refine ⟨Γ,fun _ _ => rfl,?_,?_,hP⟩
  · intro t
    change (((L^[n-0]) (inv ((j:ℝ)+(t:ℝ)),z)).1:Circle)=((t:ℝ):Circle)
    rw [Nat.sub_zero,hInv,AddCircle.coe_add]
    have hj : (((j:ℤ):ℝ):Circle)=0 :=
      (AddCircle.coe_eq_zero_iff _).2 ⟨j,by simp [zsmul_eq_mul]⟩
    rw [hj,zero_add]
  · intro i hi t
    change F (liftProjection (pastRecord L (inv ((j:ℝ)+(t:ℝ)),z) n (i+1))) =
      liftProjection (pastRecord L (inv ((j:ℝ)+(t:ℝ)),z) n i)
    rw [←hLift _,pastRecord_consistent L _ hi]

/-- Consistent plaque histories are closed, also with the map
allowed to vary in the compact-open topology. -/
theorem isClosed_consistent_plaque_histories {I X : Type*} [PseudoMetricSpace I]
    [MetricSpace X] [LocallyCompactSpace X] :
    IsClosed {q : C(X,X) × (ℕ→UnitLipPlaque I X) |
      ∀ i : ℕ, ∀ t : I, q.1 (((q.2 (i+1)).1 : C(I,X)) t)=((q.2 i).1 : C(I,X)) t} := by
  have hEval (i : ℕ) (t : I) :
      Continuous (fun q : C(X,X) × (ℕ→UnitLipPlaque I X) => ((q.2 i).1 : C(I,X)) t) :=
    (continuous_eval_const t).comp (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  have he : {q : C(X,X) × (ℕ→UnitLipPlaque I X) |
      ∀ i : ℕ, ∀ t : I, q.1 (((q.2 (i+1)).1 : C(I,X)) t)=((q.2 i).1 : C(I,X)) t} =
      ⋂ i : ℕ, ⋂ t : I, {q | q.1 (((q.2 (i+1)).1 : C(I,X)) t)=((q.2 i).1 : C(I,X)) t} := by
    ext q
    simp
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun t =>
    isClosed_eq (continuous_fst.eval (hEval (i+1) t)) (hEval i t)

#print axioms pastRecord_append
#print axioms pastRecord_consistent
#print axioms coupled_past_dist
#print axioms unitLipPlaque_compact
#print axioms coupled_unit_history_plaque
#print axioms isClosed_consistent_plaque_histories

end
end BasinCrisis
