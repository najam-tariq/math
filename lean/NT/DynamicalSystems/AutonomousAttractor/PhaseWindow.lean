import NT.DynamicalSystems.AutonomousAttractor.Discrepancy

namespace AutonomousStrange

open Set Filter Function
open scoped BigOperators Topology NNReal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A bounded Lipschitz window isolating a point from finitely
many other phases. This lemma does not assert a smooth window on
an arbitrary metric phase space. -/
theorem exists_phase_window (S : Set Y) (hS : S.Finite) {y₀ : Y} (hy : y₀∉S) :
    ∃ (b : Y→ℝ) (B : ℝ≥0), LipschitzWith B b ∧ (∀ y, 0≤b y ∧ b y≤1) ∧ b y₀=1 ∧ ∀ y∈S, b y=0 := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hS.isClosed.isOpen_compl.mem_nhds hy)
  let b := fun y => max 0 (1-dist y y₀/r)
  let B : ℝ≥0 := ⟨r⁻¹,inv_nonneg.mpr hr.le⟩
  have hd : LipschitzWith B (fun y : Y => 1-dist y y₀/r) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq]
    rw [show 1-dist x y₀/r-(1-dist y y₀/r) = (dist y y₀ - dist x y₀)*r⁻¹ by
       simp only [div_eq_mul_inv]; ring,abs_mul,abs_of_pos (inv_pos.mpr hr)]
    have h := (LipschitzWith.dist_left y₀).dist_le_mul y x
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_comm y x] at h
    change _≤r⁻¹*dist x y
    simpa only [mul_comm _ r⁻¹] using mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hr.le)
  refine ⟨b,B,hd.const_max 0,fun y => ⟨le_max_left _ _,max_le (by norm_num)
    (sub_le_self _ (div_nonneg dist_nonneg hr.le))⟩,by simp [b],?_⟩
  intro y hy'
  have hN : ¬dist y y₀<r := fun hl => (hball (Metric.mem_ball.mpr hl)) hy'
  have hd : (1:ℝ)≤dist y y₀/r := (le_div_iff₀ hr).mpr (by simpa only [one_mul] using le_of_not_gt hN)
  exact max_eq_left (sub_nonpos.mpr hd)

theorem geometric_tail_abs {f : ℕ→ℝ} {r C : ℝ} (hr₀ : 0≤r) (hr₁ : r<1)
    (hb : ∀ n, |f n|≤C*r^n) (N : ℕ) :
    |∑' j, f (j+N)|≤C*r^N*(1-r)⁻¹ := by
  have hs := ((summable_geometric_of_lt_one hr₀ hr₁).mul_left (C*r^N)).hasSum
  rw [tsum_mul_left,tsum_geometric_of_lt_one hr₀ hr₁] at hs
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded hs (fun j => by
    rw [Real.norm_eq_abs]
    calc
      _ ≤ C*r^(j+N) := hb _
      _ = _ := by rw [pow_add]; ring)

/-- Same-phase distinct fiber points and an exponentially close
forward pair yield a non-Lipschitz continuous response graph.
Phase separation at finitely many forward and backward iterates
allows the leading bilateral term to dominate both tails. -/
theorem exists_nonLipschitz_response_from_windows {I : Type*} (windows : I → Y → ℝ)
    (hWindow : ∀ (S : Set Y), S.Finite → ∀ y₀ ∉ S,
      ∃ i B, LipschitzWith B (windows i) ∧ (∀ y, 0 ≤ windows i y ∧ windows i y ≤ 1) ∧
        windows i y₀ = 1 ∧ ∀ y ∈ S, windows i y = 0)
    (F : X ≃ₜ X)
    {ρ k M A : ℝ} (hρ : 0<ρ) (hρ₁ : ρ<1) (hk : 0≤k) (hkr : k<ρ)
    (hM₀ : 0≤M)
    {phase : X→Y} (hphase : Continuous phase) {w : X→ℝ} {L : ℝ≥0}
    (hw : LipschitzWith L w) (hM : ∀ z, |w z|≤M) {x y : X} (hxy : w x≠w y)
    (hd : ∀ n, dist ((F^[n]) x) ((F^[n]) y)≤A*k^n)
    (hfor : ∀ n, phase ((F^[n]) x)=phase ((F^[n]) y))
    (hback : ∀ n, phase ((F.symm^[n]) x)=phase ((F.symm^[n]) y))
    (hfor0 : ∀ n, phase ((F^[n+1]) x)≠phase x)
    (hback0 : ∀ n, phase ((F.symm^[n+1]) x)≠phase x) :
    ∃ i : I, let h := fun z => windows i (phase z)*w z
      Continuous h ∧ (∀ z, |h z|≤M) ∧
      (∀ J : ℝ≥0, LipschitzWith J phase → ∃ H : ℝ≥0, LipschitzWith H h) ∧
      ¬∃ L' : ℝ≥0, LipschitzWith L' (responseGraph F ρ h) := by
  classical
  let lead := ρ⁻¹*(w x-w y)
  let Cp := ρ⁻¹*((L:ℝ)*A)
  let Cn := 2*M
  let r := k/ρ
  have hr₀ : 0≤r := div_nonneg hk hρ.le
  have hr₁ : r<1 := (div_lt_one hρ).mpr hkr
  have hlead : 0 < |lead| := abs_pos.mpr (mul_ne_zero (inv_ne_zero hρ.ne') (sub_ne_zero.mpr hxy))
  have htn : Tendsto (fun N : ℕ => Cn*ρ^N*(1-ρ)⁻¹) atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (show |ρ|<1 by rwa [abs_of_pos hρ])
    simpa only [mul_zero,zero_mul] using (ht.const_mul Cn).mul_const (1-ρ)⁻¹
  have htp : Tendsto (fun N : ℕ => Cp*r^N*(1-r)⁻¹) atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (show |r|<1 by rwa [abs_of_nonneg hr₀])
    simpa only [mul_zero,zero_mul] using (ht.const_mul Cp).mul_const (1-r)⁻¹
  have ht := htn.add htp
  rw [zero_add] at ht
  obtain ⟨N,hN₁,hsmall⟩ := ((eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds hlead))).exists
  let S : Set Y := (Set.range fun i : Fin N => phase ((F^[i.val+1]) x)) ∪
    (Set.range fun i : Fin N => phase ((F.symm^[i.val+1]) x))
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hnot : phase x∉S := by
    rintro (⟨i,hi⟩|⟨i,hi⟩)
    · exact hfor0 i hi
    · exact hback0 i hi
  obtain ⟨i,B,hb,hb01,hb1,hb0⟩ := hWindow S hS (phase x) hnot
  let b := windows i
  let h := fun z => b (phase z)*w z
  have hh : Continuous h := (hb.continuous.comp hphase).mul hw.continuous
  have hhM (z : X) : |h z|≤M := by
    unfold h
    rw [abs_mul,abs_of_nonneg (hb01 _).1]
    exact (mul_le_mul_of_nonneg_right (hb01 _).2 (abs_nonneg _)).trans (by simpa using hM z)
  have hL (n : ℕ) :
      |h ((F^[n]) x)-h ((F^[n]) y)|≤((L:ℝ)*A)*k^n := by
    unfold h
    rw [← hfor n,← mul_sub,abs_mul,abs_of_nonneg (hb01 _).1]
    have hw' := hw.dist_le_mul ((F^[n]) x) ((F^[n]) y)
    rw [Real.dist_eq] at hw'
    calc
      _ ≤ |w ((F^[n]) x)-w ((F^[n]) y)| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb01 _).2 (abs_nonneg _)
      _ ≤ (L:ℝ)*dist ((F^[n]) x) ((F^[n]) y) := hw'
      _ ≤ (L:ℝ)*(A*k^n) := mul_le_mul_of_nonneg_left (hd n) L.coe_nonneg
      _ = _ := by ring
  have hPosSum := increment_summable F hρ hk hkr hL
  let neg := fun n => ρ^n*(h ((F.symm^[n+1]) x)-h ((F.symm^[n+1]) y))
  have hnegBound (n : ℕ) : |neg n|≤Cn*ρ^n := by
    unfold neg
    rw [abs_mul,abs_of_nonneg (pow_nonneg hρ.le _),mul_comm Cn]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (by simpa only [Cn,two_mul] using add_le_add (hhM ((F.symm^[n+1]) x)) (hhM ((F.symm^[n+1]) y))))
      (pow_nonneg hρ.le _)
  have hnegS : Summable neg := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hρ.le hρ₁).mul_left Cn)
    (by simpa only [Real.norm_eq_abs] using hnegBound)
  have hnZeros : ∑ i ∈ Finset.range N, neg i=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hphase' : phase ((F.symm^[i+1]) x)∈S :=
      Or.inr ⟨⟨i,Finset.mem_range.mp hi⟩,rfl⟩
    simp only [neg,h,b,← hback (i+1),hb0 _ hphase',zero_mul,sub_zero,mul_zero]
  have hiLead : increment F ρ h x y 0=lead := by
    have h0 : phase x=phase y := hfor 0
    simp [increment,lead,h,b,← h0,hb1]
  have hpWindow :
      (∑ i ∈ Finset.range N, increment F ρ h x y i)=lead := by
    rw [Finset.sum_eq_single 0]
    · exact hiLead
    · intro i hi hi0
      have hip : 0 < i := Nat.pos_of_ne_zero hi0
      have hphase' : phase ((F^[i]) x)∈S := by
        refine Or.inl ⟨⟨i-1,by have hh := Finset.mem_range.mp hi; omega⟩,?_⟩
        change phase ((F^[i-1+1]) x)=_
        rw [Nat.sub_add_cancel hip]
      simp [increment,h,b,← hfor i,hb0 _ hphase']
    · intro hn
      exact (hn (Finset.mem_range.mpr hN₁)).elim
  have hNid := hnegS.sum_add_tsum_nat_add N
  rw [hnZeros,zero_add] at hNid
  have hPid := hPosSum.sum_add_tsum_nat_add N
  rw [hpWindow] at hPid
  have hnegDiff : responseGraph F ρ h x-responseGraph F ρ h y=∑' n, neg n := by
    unfold responseGraph
    rw [← (responseGraph_summable F hρ.le hρ₁ h hhM x).tsum_sub
      (responseGraph_summable F hρ.le hρ₁ h hhM y)]
    simp only [neg,mul_sub]
  have hdisc : discrepancy F ρ h x y≠0 := by
    intro h0
    rw [discrepancy,hnegDiff,← hNid,← hPid] at h0
    have hNb := geometric_tail_abs hρ.le hρ₁ hnegBound N
    have hPb := geometric_tail_abs hr₀ hr₁ (increment_geometric_bound F hρ hL) N
    have he : lead= -((∑' j, neg (j+N))+(∑' j, increment F ρ h x y (j+N))) := by
      linarith only [h0]
    rw [he,abs_neg] at hsmall
    exact (not_lt_of_ge ((abs_add_le _ _).trans (add_le_add hNb hPb))) hsmall
  refine ⟨i,hh,hhM,?_,response_not_lipschitz_of_discrepancy F hρ hρ₁ hk hkr h hhM hd hPosSum hdisc⟩
  intro J hLip
  let H : ℝ≥0 := ⟨L+(B*J)*M,by positivity⟩
  refine ⟨H,LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  have hp := (hb.comp hLip).dist_le_mul u v
  have hw' := hw.dist_le_mul u v
  simp only [Real.dist_eq,Function.comp_apply,NNReal.coe_mul] at hp hw'
  rw [Real.dist_eq,show h u-h v = b (phase u)*(w u-w v)+(b (phase u)-b (phase v))*w v by
    unfold h; ring]
  have hu : |b (phase u)| ≤ 1 :=
    (abs_of_nonneg (show 0 ≤ b (phase u) from (hb01 (phase u)).1)).le.trans (hb01 (phase u)).2
  calc
    _ ≤ |b (phase u)| *|w u-w v| + |b (phase u)-b (phase v)| *|w v| := by
      simpa only [abs_mul] using abs_add_le (b (phase u)*(w u-w v)) ((b (phase u)-b (phase v))*w v)
    _ ≤ 1*((L:ℝ)*dist u v) + ((B:ℝ)*(J:ℝ)*dist u v)*M := by
      apply add_le_add
      · exact mul_le_mul hu
          hw' (abs_nonneg _) zero_le_one
      · exact mul_le_mul hp (hM v) (abs_nonneg _) (by positivity)
    _ = _ := by dsimp [H]; ring


theorem exists_nonLipschitz_response (F : X ≃ₜ X)
    {ρ k M A : ℝ} (hρ : 0<ρ) (hρ₁ : ρ<1) (hk : 0≤k) (hkr : k<ρ)
    (hM₀ : 0≤M)
    {phase : X→Y} (hphase : Continuous phase) {w : X→ℝ} {L : ℝ≥0}
    (hw : LipschitzWith L w) (hM : ∀ z, |w z|≤M) {x y : X} (hxy : w x≠w y)
    (hd : ∀ n, dist ((F^[n]) x) ((F^[n]) y)≤A*k^n)
    (hfor : ∀ n, phase ((F^[n]) x)=phase ((F^[n]) y))
    (hback : ∀ n, phase ((F.symm^[n]) x)=phase ((F.symm^[n]) y))
    (hfor0 : ∀ n, phase ((F^[n+1]) x)≠phase x)
    (hback0 : ∀ n, phase ((F.symm^[n+1]) x)≠phase x) :
    ∃ h : X→ℝ, Continuous h ∧ (∀ z, |h z|≤M) ∧
      (∀ J : ℝ≥0, LipschitzWith J phase → ∃ H : ℝ≥0, LipschitzWith H h) ∧
      ¬∃ L' : ℝ≥0, LipschitzWith L' (responseGraph F ρ h) := by
  obtain ⟨i,hi⟩ := exists_nonLipschitz_response_from_windows (id : (Y→ℝ)→Y→ℝ)
    (fun S hS _ hy => exists_phase_window S hS hy) F hρ hρ₁ hk hkr hM₀ hphase hw hM hxy
    hd hfor hback hfor0 hback0
  exact ⟨_,hi⟩

#print axioms exists_nonLipschitz_response_from_windows
#print axioms exists_nonLipschitz_response

end AutonomousStrange
