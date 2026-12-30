import Witness.LanfordBoundedOrbits

namespace FeigenbaumTangency
open Set Filter Function
open scoped ENNReal Topology NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "P" => OrbitPoint E
local notation "X" => BoundedOrbit P

def orbitNonlinearCoord (q : ℝ) (n : ℕ) : X →L[ℝ] P :=
  let L := (-q) • ((ContinuousLinearMap.fst ℝ ℝ E).comp (boundedOrbitEval n))
  let S := ContinuousLinearMap.snd ℝ ℝ E
  L.prod (n.casesOn 0 (fun k => S.comp (boundedOrbitEval k)))

@[simp] theorem orbitNonlinearCoord_apply (q : ℝ) (n : ℕ) (z : X) :
    orbitNonlinearCoord q n z=((-q)*(z n).1,n.casesOn 0 (fun k => (z k).2)) := by
  cases n <;> rfl

def orbitNonlinearLift (q : ℝ) (hq : |q|≤1) : X →L[ℝ] X :=
  boundedOrbitCLM (orbitNonlinearCoord q) (K:=1) (fun n z => by
    rw [orbitNonlinearCoord_apply,Prod.norm_def,one_mul]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs,abs_mul,abs_neg]
      simpa only [one_mul] using mul_le_mul hq
        ((norm_fst_le (z n)).trans (boundedOrbit_point_norm z n)) (abs_nonneg _) (by norm_num)
    · cases n with
      | zero => exact (norm_zero (E:=E)).le.trans (norm_nonneg _)
      | succ k => exact (norm_snd_le (z k)).trans (boundedOrbit_point_norm z k))

theorem orbitNonlinearLift_norm_le (q : ℝ) (hq : |q|≤1) (z : X) :
    ‖orbitNonlinearLift q hq z‖≤‖z‖ := by
  apply boundedOrbit_norm_le
  intro n
  change ‖orbitNonlinearCoord q n z‖≤‖z‖
  rw [orbitNonlinearCoord_apply,Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_neg]
    simpa only [one_mul] using mul_le_mul hq
      ((norm_fst_le (z n)).trans (boundedOrbit_point_norm z n)) (abs_nonneg _) (by norm_num)
  · cases n with
    | zero => exact (norm_zero (E:=E)).le.trans (norm_nonneg _)
    | succ k => exact (norm_snd_le (z k)).trans (boundedOrbit_point_norm z k)

def orbitClippedNonlinearity (H : P→P) (r : ℝ) (hr : 0≤r)
    (hH : ∀ x, ‖x‖≤r → ‖H x‖≤ ((1:ℝ)/100)*‖x‖) (z : X) : X :=
  boundedOrbitOf (fun n => if ‖z n‖≤r then H (z n) else 0) (C:=((1:ℝ)/100)*r) (fun n => by
    change ‖(if ‖z n‖≤r then H (z n) else 0)‖≤_
    split_ifs with hz
    · exact (hH _ hz).trans (mul_le_mul_of_nonneg_left hz (by norm_num))
    · rw [norm_zero]
      positivity)

theorem orbitClippedNonlinearity_apply {H : P→P} {r : ℝ} {hr : 0≤r}
    {hH : ∀ x, ‖x‖≤r → ‖H x‖≤ ((1:ℝ)/100)*‖x‖} {z : X} (hz : ‖z‖≤r) (n : ℕ) :
    orbitClippedNonlinearity H r hr hH z n=H (z n) := by
  change (if ‖z n‖≤r then H (z n) else 0)=H (z n)
  rw [if_pos ((boundedOrbit_point_norm z n).trans hz)]

theorem orbitClippedNonlinearity_sub_le {H : P→P} {r : ℝ} {hr : 0≤r}
    {hH : ∀ x, ‖x‖≤r → ‖H x‖≤ ((1:ℝ)/100)*‖x‖}
    (hLip : ∀ x y, ‖x‖≤r → ‖y‖≤r → ‖H x-H y‖≤((1:ℝ)/100)*‖x-y‖)
    {z w : X} (hz : ‖z‖≤r) (hw : ‖w‖≤r) :
    ‖orbitClippedNonlinearity H r hr hH z-orbitClippedNonlinearity H r hr hH w‖≤
      ((1:ℝ)/100)*‖z-w‖ := by
  apply boundedOrbit_norm_le
  intro n
  rw [lp.coeFn_sub,Pi.sub_apply,orbitClippedNonlinearity_apply hz,orbitClippedNonlinearity_apply hw]
  exact (hLip _ _ ((boundedOrbit_point_norm z n).trans hz)
    ((boundedOrbit_point_norm w n).trans hw)).trans
      (mul_le_mul_of_nonneg_left (boundedOrbit_point_norm (z-w) n) (by norm_num))

def stableOrbitUpdate (lam : ℝ) (B : E →L[ℝ] E) (H : P→P) (r : ℝ)
    (h1 : |lam⁻¹|≤1) (hr : 0≤r)
    (hH : ∀ x, ‖x‖≤r → ‖H x‖≤ ((1:ℝ)/100)*‖x‖) (y : E) (z : X) : X :=
  orbitDrift lam⁻¹ B z+orbitNonlinearLift lam⁻¹ h1 (orbitClippedNonlinearity H r hr hH z)+orbitSeed y

theorem stableOrbitUpdate_sub_le {lam : ℝ} {B : E →L[ℝ] E} {H : P→P}
    {r : ℝ} {h1 : |lam⁻¹|≤1} {hr : 0≤r}
    {hH : ∀ x, ‖x‖≤r → ‖H x‖≤ ((1:ℝ)/100)*‖x‖}
    (hlam : |lam⁻¹|≤(49:ℝ)/50) (hB : ‖B‖≤(49:ℝ)/50)
    (hLip : ∀ x y, ‖x‖≤r → ‖y‖≤r → ‖H x-H y‖≤((1:ℝ)/100)*‖x-y‖)
    {z w : X} (hz : ‖z‖≤r) (hw : ‖w‖≤r) (y : E) :
    ‖stableOrbitUpdate lam B H r h1 hr hH y z-stableOrbitUpdate lam B H r h1 hr hH y w‖≤
      ((99:ℝ)/100)*‖z-w‖ := by
  let d := orbitDrift lam⁻¹ B
  let N := orbitNonlinearLift (E:=E) lam⁻¹ h1
  let G := orbitClippedNonlinearity H r hr hH
  change ‖d z+N (G z)+orbitSeed y-(d w+N (G w)+orbitSeed y)‖≤_
  have he : d z+N (G z)+orbitSeed y-(d w+N (G w)+orbitSeed y) =
      d (z-w)+N (G z-G w) := by rw [map_sub,map_sub]; abel
  rw [he]
  have hd := (d.le_opNorm (z-w)).trans
    (mul_le_mul_of_nonneg_right ((orbitDrift_norm_le _ _).trans (max_le hlam hB)) (norm_nonneg _))
  have hN := (orbitNonlinearLift_norm_le lam⁻¹ h1 (G z-G w)).trans
    (orbitClippedNonlinearity_sub_le hLip hz hw)
  exact (norm_add_le _ _).trans (by linarith only [hd,hN])

theorem stableOrbitUpdate_zero {lam : ℝ} {B : E →L[ℝ] E} {H : P→P}
    {r : ℝ} {h1 : |lam⁻¹|≤1} {hr : 0≤r}
    {hH : ∀ x, ‖x‖≤r → ‖H x‖≤ ((1:ℝ)/100)*‖x‖}
    (h0 : H 0=0) (y : E) : stableOrbitUpdate lam B H r h1 hr hH y 0=orbitSeed y := by
  have hz : orbitClippedNonlinearity H r hr hH 0=0 := by
    apply lp.ext
    funext n
    rw [orbitClippedNonlinearity_apply (le_trans (norm_zero (E:=X)).le hr)]
    exact h0
  rw [stableOrbitUpdate,hz,map_zero,map_zero,zero_add,zero_add]

def StableOrbitConditions (lam : ℝ) (B : E →L[ℝ] E) (H : P→P) (r : ℝ)
    (y : E) (z : X) : Prop :=
  ‖z‖≤r ∧ (z 0).2=y ∧
    ∀ n, z (n+1)=(lam*(z n).1,B (z n).2)+H (z n)

theorem stableOrbitUpdate_fixed_iff {lam : ℝ} {B : E →L[ℝ] E} {H : P→P}
    {r : ℝ} {h1 : |lam⁻¹|≤1} {hr : 0≤r}
    {hH : ∀ x, ‖x‖≤r → ‖H x‖≤ ((1:ℝ)/100)*‖x‖}
    (hlam : lam≠0) {z : X} (hz : ‖z‖≤r) (y : E) :
    stableOrbitUpdate lam B H r h1 hr hH y z=z ↔ StableOrbitConditions lam B H r y z := by
  have hAt (n : ℕ) : stableOrbitUpdate lam B H r h1 hr hH y z n =
      (lam⁻¹*(z (n+1)).1,n.casesOn 0 (fun k => B (z k).2))+
      ((-lam⁻¹)*(H (z n)).1,n.casesOn 0 (fun k => (H (z k)).2))+
        (0,n.casesOn y (fun _ => 0)) := by
    change (orbitDrift lam⁻¹ B z+orbitNonlinearLift lam⁻¹ h1
      (orbitClippedNonlinearity H r hr hH z)+orbitSeed y) n=_
    rw [lp.coeFn_add,Pi.add_apply,lp.coeFn_add,Pi.add_apply]
    change orbitDriftCoord lam⁻¹ B n z+
      orbitNonlinearCoord lam⁻¹ n (orbitClippedNonlinearity H r hr hH z)+orbitSeedCoord n y=_
    rw [orbitDriftCoord_apply,orbitNonlinearCoord_apply,orbitSeedCoord_apply,
      orbitClippedNonlinearity_apply hz]
    cases n with
    | zero => rfl
    | succ n =>
      change _ + ((-lam⁻¹)*(H (z (n+1))).1,
        (orbitClippedNonlinearity H r hr hH z n).2) + _ = _
      rw [orbitClippedNonlinearity_apply hz]
  constructor
  · intro h
    have hn (n : ℕ) : _ = z n := (hAt n).symm.trans (congrArg (fun f : X => f n) h)
    refine ⟨hz,?_,?_⟩
    · have hh := (congrArg Prod.snd (hn 0)).symm
      change (z 0).2=0+0+y at hh
      simpa only [zero_add] using hh
    · intro n
      have hu := congrArg Prod.fst (hn n)
      have hs := congrArg Prod.snd (hn (n+1))
      apply Prod.ext
      · change (z (n+1)).1=lam*(z n).1+(H (z n)).1
        change lam⁻¹*(z (n+1)).1+(-lam⁻¹)*(H (z n)).1+0=(z n).1 at hu
        field_simp at hu
        linarith only [hu]
      · change (z (n+1)).2=B (z n).2+(H (z n)).2
        simpa only [Prod.fst_add,Prod.snd_add,Nat.casesOn,add_zero] using hs.symm
  · rintro ⟨_,hy,hzRec⟩
    apply lp.ext
    funext n
    rw [hAt]
    apply Prod.ext
    · have hh := congrArg Prod.fst (hzRec n)
      change (z (n+1)).1=lam*(z n).1+(H (z n)).1 at hh
      change lam⁻¹*(z (n+1)).1+(-lam⁻¹)*(H (z n)).1+0=(z n).1
      rw [hh]
      field_simp
      ring
    · cases n with
      | zero => simpa using hy.symm
      | succ n =>
        have hs := congrArg Prod.snd (hzRec n)
        change B (z n).2+(H (z n)).2+0=(z (n+1)).2
        simpa only [add_zero] using hs.symm

/-- Every sufficiently small stable coordinate gives exactly
one whole forward orbit in the same closed chart ball. -/
theorem existsUnique_stableOrbit [CompleteSpace E] {lam : ℝ} {B : E →L[ℝ] E} {H : P→P}
    {r : ℝ} (hr : 0<r) (hlam0 : lam≠0) (hlam : |lam⁻¹|≤(49:ℝ)/50)
    (hB : ‖B‖≤(49:ℝ)/50) (h0 : H 0=0)
    (hLip : ∀ x y, ‖x‖≤r → ‖y‖≤r → ‖H x-H y‖≤((1:ℝ)/100)*‖x-y‖)
    {y : E} (hy : ‖y‖≤((1:ℝ)/100)*r) :
    ∃! z : X, StableOrbitConditions lam B H r y z := by
  have h1 : |lam⁻¹|≤1 := hlam.trans (by norm_num)
  have hH (x : P) (hx : ‖x‖≤r) : ‖H x‖≤((1:ℝ)/100)*‖x‖ := by
    simpa only [h0,sub_zero] using hLip x 0 hx (by simpa only [norm_zero] using hr.le)
  let F := stableOrbitUpdate lam B H r h1 hr.le hH y
  let C := Metric.closedBall (0:X) r
  have hC : ∀ {z}, z∈C ↔ ‖z‖≤r := fun {z} => by
    rw [show C=Metric.closedBall (0:X) r from rfl, Metric.mem_closedBall,dist_zero_right]
  have hz0 : (0:X)∈C := Metric.mem_closedBall_self hr.le
  have hD : ∀ z∈C, ∀ w∈C, ‖F z-F w‖≤((99:ℝ)/100)*‖z-w‖ :=
    fun z hz w hw => stableOrbitUpdate_sub_le hlam hB hLip (hC.mp hz) (hC.mp hw) y
  have hL : LipschitzOnWith ((99:ℝ≥0)/100) F C := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z hz w hw
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_ofNat] using hD z hz w hw
  have hM : MapsTo F C C := by
    intro z hz
    apply hC.mpr
    have h := hD z hz 0 hz0
    have hF0 : F 0=orbitSeed y := stableOrbitUpdate_zero h0 y
    rw [sub_zero,hF0] at h
    have hA := norm_add_le (F z-orbitSeed y) (orbitSeed y)
    rw [sub_add_cancel] at hA
    linarith only [h,hA,(orbitSeed_norm_le y).trans hy,hC.mp hz]
  let f : C → C := hM.restrict F C C
  have hf : ContractingWith ((99:ℝ≥0)/100) f := ⟨by norm_num,hL.mapsToRestrict hM⟩
  letI : CompleteSpace C := Metric.isClosed_closedBall.completeSpace_coe
  letI : Nonempty C := ⟨⟨0,hz0⟩⟩
  let z := ContractingWith.fixedPoint f hf
  have hz : F z=z.val := congrArg Subtype.val hf.fixedPoint_isFixedPt
  refine ⟨z.val,(stableOrbitUpdate_fixed_iff hlam0 (hC.mp z.property) y).mp hz,?_⟩
  intro w hw
  have hwC := hC.mpr hw.1
  have hfW : F w=w := (stableOrbitUpdate_fixed_iff hlam0 hw.1 y).mpr hw
  have h := hD w hwC z.val z.property
  rw [hfW,hz] at h
  have hn : ‖w-z.val‖≤0 := by linarith only [h]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)

def orbitSuffix (z : X) (m : ℕ) : X :=
  boundedOrbitOf (fun k => z (m+k)) (fun _ => boundedOrbit_point_norm z _)

theorem stableOrbitConditions_exponentialDecay
    {lam : ℝ} {B : E →L[ℝ] E} {H : P→P} {r : ℝ}
    (hlam0 : lam≠0) (hlam : |lam⁻¹|≤(49:ℝ)/50) (hB : ‖B‖≤(49:ℝ)/50)
    (hH : ∀ x, ‖x‖≤r → ‖H x‖≤ ((1:ℝ)/100)*‖x‖)
    {y : E} {z : X} (hz : StableOrbitConditions lam B H r y z) (m : ℕ) :
    ‖z m‖≤(((99:ℝ)/100)^m)*r := by
  have hR (m : ℕ) : ‖H (z m)‖≤((1:ℝ)/100)*‖z m‖ :=
    hH _ ((boundedOrbit_point_norm z m).trans hz.1)
  have hS (j k : ℕ) : ‖z (j+k)‖≤‖orbitSuffix z j‖ :=
    boundedOrbit_point_norm (orbitSuffix z j) k
  have hD (j : ℕ) : ‖orbitSuffix z (j+1)‖≤((99:ℝ)/100)*‖orbitSuffix z j‖ := by
    apply boundedOrbit_norm_le
    intro k
    let n := j+k
    let M := ‖orbitSuffix z j‖
    change ‖z ((j+1)+k)‖≤((99:ℝ)/100)*M
    rw [show (j+1)+k=n+1 by dsimp [n]; omega,Prod.norm_def]
    have hS₀ : ‖z n‖≤M := hS j k
    have hS₁ : ‖z (n+1)‖≤M := by simpa only [n,Nat.add_assoc] using hS j (k+1)
    have hS₂ : ‖z (n+1+1)‖≤M := by simpa only [n,Nat.add_assoc] using hS j (k+1+1)
    apply max_le
    · have he := congrArg Prod.fst (hz.2.2 (n+1))
      change (z (n+1+1)).1=lam*(z (n+1)).1+(H (z (n+1))).1 at he
      have h : (z (n+1)).1=lam⁻¹*((z (n+1+1)).1-(H (z (n+1))).1) := by
        rw [he]
        field_simp
        ring
      rw [h,norm_mul,Real.norm_eq_abs lam⁻¹]
      have uh := (norm_fst_le (z (n+1+1))).trans hS₂
      have uh' := (norm_fst_le (H (z (n+1)))).trans ((hR (n+1)).trans
        (mul_le_mul_of_nonneg_left hS₁ (by norm_num)))
      have hE := norm_sub_le ((z (n+1+1)).1) ((H (z (n+1))).1)
      have hBound := mul_le_mul hlam (show ‖(z (n+1+1)).1-(H (z (n+1))).1‖≤
        M+((1:ℝ)/100)*M by linarith only [uh,uh',hE]) (norm_nonneg _) (by norm_num)
      linarith only [hBound,show 0≤M from norm_nonneg _]
    · have h := congrArg Prod.snd (hz.2.2 n)
      change (z (n+1)).2=B (z n).2+(H (z n)).2 at h
      rw [h]
      have hb := (B.le_opNorm _).trans (mul_le_mul hB
        ((norm_snd_le (z n)).trans hS₀) (norm_nonneg _) (by norm_num))
      have hH := (norm_snd_le (H (z n))).trans ((hR n).trans
        (mul_le_mul_of_nonneg_left hS₀ (by norm_num)))
      exact (norm_add_le _ _).trans (by linarith only [hb,hH])
  have hInd (j : ℕ) : ‖orbitSuffix z j‖≤(((99:ℝ)/100)^j)*r := by
    induction j with
    | zero =>
      rw [pow_zero,one_mul]
      exact (boundedOrbit_norm_le (fun k => boundedOrbit_point_norm z (0+k))).trans hz.1
    | succ j ih =>
      exact ((hD j).trans (mul_le_mul_of_nonneg_left ih (by norm_num))).trans_eq (by rw [pow_succ]; ring)
  simpa only [Nat.add_zero] using (hS m 0).trans (hInd m)

#print axioms stableOrbitConditions_exponentialDecay

#print axioms existsUnique_stableOrbit

end
end FeigenbaumTangency
