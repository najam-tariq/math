import NT.DynamicalSystems.BasinCrisis.OrbitBoxFixedPoint

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology BoundedContinuousFunction BasinCrisis

noncomputable section

def orbitBoxSeminorm (N : Seminorm ℝ CenterVector) : Seminorm ℝ LiftState :=
  Seminorm.of (orbitBoxNorm N)
    (fun u v => max_le
      ((norm_add_le u.1 v.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((map_add_le_add N u.2 v.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _))))
    (fun a z => by
      change max ‖a • z.1‖ (N (a • z.2))=‖a‖*max ‖z.1‖ (N z.2)
      rw [norm_smul,map_smul_eq_mul]
      exact (mul_max_of_nonneg (a:=‖a‖) (b:=‖z.1‖) (c:=N z.2) (norm_nonneg a)).symm)

theorem orbitBoxSeminorm_continuous (N : Seminorm ℝ CenterVector) {B : ℝ} (hB : 1 ≤ B)
    (hN : ∀ v, ‖v‖ ≤ N v ∧ N v ≤ B*‖v‖) : Continuous (orbitBoxSeminorm N : LiftState→ℝ) := by
  apply Seminorm.continuous_of_forall'
  intro e he
  have hB' : 0 < B := zero_lt_one.trans_le hB
  apply Filter.mem_of_superset (Metric.closedBall_mem_nhds (0:LiftState) (div_pos he hB'))
  intro w hw
  have h : ‖w‖ ≤ e/B := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
  change orbitBoxSeminorm N (w-0) ≤ e
  rw [sub_zero]
  exact (orbitBoxNorm_compare N hB hN w).2.trans (by
    have hh := (le_div_iff₀ hB').mp h
    linarith only [mul_comm B ‖w‖,hh])

set_option maxHeartbeats 2100000 in
/-- Solve the stable coordinate forward and the expanding
coordinate backward in the same sequence box. The resulting
bounded forward orbits form a Lipschitz graph over their
initial center coordinates. -/
theorem mixed_orbit_box
    (N : ℕ→Seminorm ℝ CenterVector) (B : ℕ→ℝ)
    (hB : ∀ j, 1 ≤ B j) (hN : ∀ j v, ‖v‖ ≤ N j v ∧ N j v ≤ B j*‖v‖)
    (a : ℕ→ℝ) (A : ℕ→CenterVector→L[ℝ] CenterVector) (E : ℕ→LiftState→LiftState)
    {Λ b e r : ℝ} (hΛ : 1<Λ) (ha : ∀ j, Λ ≤ a j)
    (hb : 0 ≤ b) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hRoom₁ : (1+e)/Λ < 1) (hRoom₂ : b+e < 1)
    (hA : ∀ j z, N (j+1) (A j z) ≤ b*N j z)
    (hZero : ∀ j, E j 0=0)
    (hE : ∀ j u v, orbitBoxNorm (N j) u ≤ r → orbitBoxNorm (N j) v ≤ r →
      orbitBoxNorm (N (j+1)) (E j u-E j v) ≤ e*orbitBoxNorm (N j) (u-v)) :
    ∃ z : {s : CenterVector // N 0 s ≤ r}→ℕ→LiftState,
      (∀ s, s.val=0 → z s=0) ∧
      (∀ s, (z s 0).2=s.val ∧ ∀ j,
        orbitBoxNorm (N j) (z s j) ≤ r ∧ z s (j+1)=(a j*(z s j).1,A j (z s j).2)+E j (z s j)) ∧
      ∀ s t j, orbitBoxNorm (N j) (z s j-z t j) ≤ N 0 (s.val-t.val) := by
  let g j := orbitBoxSeminorm (N j)
  have hg (j : ℕ) (w : LiftState) : g j w=orbitBoxNorm (N j) w := rfl
  have hLow (j : ℕ) (w : LiftState) : ‖w‖ ≤ g j w := (orbitBoxNorm_compare _ (hB j) (hN j) w).1
  have hCont (j : ℕ) : Continuous (g j : LiftState→ℝ) := orbitBoxSeminorm_continuous _ (hB j) (hN j)
  let q := max ((1+e)/Λ) (b+e)
  have hq : 0 ≤ q := (add_nonneg hb he).trans (le_max_right _ _)
  have hq' : q < 1 := max_lt hRoom₁ hRoom₂
  have hΛ₀ : 0<Λ := zero_lt_one.trans hΛ
  have ha₀ (j : ℕ) : 0 < a j := hΛ₀.trans_le (ha j)
  let T (s : CenterVector) (x : ℕ→LiftState) (j : ℕ) : LiftState :=
    (((x (j+1)).1-(E j (x j)).1)/a j,
      match j with
      | 0 => s
      | k+1 => A k (x k).2+(E k (x k)).2)
  have hTb (s t : CenterVector) (x y : ℕ→LiftState)
      (hx : InOrbitBox g r x) (hy : InOrbitBox g r y) (d : ℝ)
      (hd : ∀ j, g j (x j-y j) ≤ d) (j : ℕ) :
      g j (T s x j-T t y j) ≤ max (N 0 (s-t)) (q*d) := by
    have hd₀ := (norm_nonneg _).trans ((hLow 0 (x 0-y 0)).trans (hd 0))
    have herr (j : ℕ) : g (j+1) (E j (x j)-E j (y j)) ≤ e*d :=
      (hE j _ _ (hx j) (hy j)).trans (mul_le_mul_of_nonneg_left (hd j) he)
    have hF : ‖(T s x j).1-(T t y j).1‖ ≤ q*d := by
      change ‖((x (j+1)).1-(E j (x j)).1)/a j-((y (j+1)).1-(E j (y j)).1)/a j‖ ≤ _
      rw [←sub_div,show (x (j+1)).1-(E j (x j)).1-((y (j+1)).1-(E j (y j)).1)=
        ((x (j+1)).1-(y (j+1)).1)-((E j (x j)).1-(E j (y j)).1) by ring,
        norm_div,Real.norm_of_nonneg (ha₀ j).le]
      have hD1 : ‖(x (j+1)).1-(y (j+1)).1‖ ≤ d := (le_max_left _ _).trans (hd (j+1))
      have hE1 : ‖(E j (x j)).1-(E j (y j)).1‖ ≤ e*d := (le_max_left _ _).trans (herr j)
      apply (div_le_iff₀ (ha₀ j)).mpr
      have hh := (norm_sub_le ((x (j+1)).1-(y (j+1)).1)
        ((E j (x j)).1-(E j (y j)).1)).trans (add_le_add hD1 hE1)
      have hqΛ : 1+e ≤ q*Λ := (div_le_iff₀ hΛ₀).mp (le_max_left _ _)
      have hh' : (1+e)*d ≤ q*a j*d := mul_le_mul_of_nonneg_right
        (hqΛ.trans (mul_le_mul_of_nonneg_left (ha j) hq)) hd₀
      nlinarith only [hh,hh']
    change max ‖(T s x j).1-(T t y j).1‖ (N j ((T s x j).2-(T t y j).2)) ≤ _
    refine max_le (hF.trans (le_max_right _ _)) ?_
    cases j with
    | zero => exact le_max_left _ _
    | succ j =>
      change N (j+1) ((A j (x j).2+(E j (x j)).2)-(A j (y j).2+(E j (y j)).2)) ≤ _
      rw [add_sub_add_comm,←(A j).map_sub]
      have hD2 : N j ((x j).2-(y j).2) ≤ d := (le_max_right _ _).trans (hd j)
      have hE2 : N (j+1) ((E j (x j)).2-(E j (y j)).2) ≤ e*d := (le_max_right _ _).trans (herr j)
      apply le_trans _ (le_max_right (N 0 (s-t)) (q*d))
      have hh := (map_add_le_add (N (j+1)) _ _).trans
        (add_le_add ((hA j _).trans (mul_le_mul_of_nonneg_left hD2 hb)) hE2)
      have hq_d := mul_le_mul_of_nonneg_right (le_max_right ((1+e)/Λ) (b+e)) hd₀
      linarith only [hh,hq_d]
  have hT0 : T 0 0=0 := by
    funext j
    cases j with
    | zero => simp [T,hZero]
    | succ j => simp [T,hZero]
  have hMaps (s : {s : CenterVector // N 0 s ≤ r}) : MapsTo (T s.val) (InOrbitBox g r) (InOrbitBox g r) := by
    intro x hx j
    have h0 : InOrbitBox g r 0 := fun j => by simpa using hr
    have hd (j : ℕ) : g j (x j-(0:ℕ→LiftState) j) ≤ r := by simpa only [Pi.zero_apply,sub_zero] using hx j
    have hh := hTb s.val 0 x 0 hx h0 r hd j
    rw [hT0,Pi.zero_apply,sub_zero,sub_zero] at hh
    exact hh.trans (max_le s.property (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hq'.le hr))
  have hFix (s : {s : CenterVector // N 0 s ≤ r}) := varying_box_fixed_point g hLow hCont hr hq hq'
    (T s.val) (hMaps s) (by
      intro x y hx hy d hd j
      have hd₀ := (norm_nonneg _).trans ((hLow 0 (x 0-y 0)).trans (hd 0))
      simpa only [sub_self,map_zero,max_eq_right (mul_nonneg hq hd₀)] using
        hTb s.val s.val x y hx hy d hd j)
  choose z hz using fun s => (hFix s).exists
  refine ⟨z,?_,fun s => ⟨?_,?_⟩,?_⟩
  · intro s hs
    have h0 : InOrbitBox g r (0 : ℕ→LiftState) := fun j => by simpa using hr
    have ht : T s.val 0=0 := by rw [hs,hT0]
    exact (hFix s).unique (hz s) ⟨h0,ht⟩
  · have h := congrArg (fun x : ℕ→LiftState => (x 0).2) (hz s).2
    exact h.symm
  · intro j
    refine ⟨(hz s).1 j,?_⟩
    apply Prod.ext
    · have h := congrArg (fun x : ℕ→LiftState => (x j).1) (hz s).2
      change ((z s (j+1)).1-(E j (z s j)).1)/a j=(z s j).1 at h
      have h' := (div_eq_iff (ha₀ j).ne').mp h
      change (z s (j+1)).1=a j*(z s j).1+(E j (z s j)).1
      linarith only [h',mul_comm (z s j).1 (a j)]
    · exact (congrArg (fun x : ℕ→LiftState => (x (j+1)).2) (hz s).2).symm
  · intro s t j
    let d := ⨆ k : ℕ, g k (z s k-z t k)
    have hD (k : ℕ) : g k (z s k-z t k) ≤ d := le_ciSup (f:=fun i => g i (z s i-z t i))
      ⟨2*r,forall_mem_range.mpr (fun i => by
        have hh := map_add_le_add (g i) (z s i) (-z t i)
        rw [←sub_eq_add_neg,map_neg_eq_map] at hh
        linarith only [hh,(hz s).1 i,(hz t).1 i])⟩ k
    have hMax : d ≤ max (N 0 (s.val-t.val)) (q*d) := ciSup_le fun k => by
      have hh := hTb s.val t.val (z s) (z t) (hz s).1 (hz t).1 d hD k
      rwa [(hz s).2,(hz t).2] at hh
    have hd₀ := (norm_nonneg _).trans ((hLow 0 _).trans (hD 0))
    have hd' : d ≤ N 0 (s.val-t.val) := by
      by_contra! hc
      have hPos : d>0 := (apply_nonneg (N 0) _).trans_lt hc
      have hq_d : q*d < d := by simpa only [one_mul] using mul_lt_mul_of_pos_right hq' hPos
      exact (not_lt_of_ge hMax) (max_lt hc hq_d)
    exact (hD j).trans hd'

#print axioms mixed_orbit_box

end
end BasinCrisis
