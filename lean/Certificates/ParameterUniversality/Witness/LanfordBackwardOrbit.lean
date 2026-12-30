import Witness.LanfordStableGraph

namespace FeigenbaumTangency
open Set Filter Function Asymptotics
open scoped NNReal Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "P" => OrbitPoint E
local notation "X" => BoundedOrbit P

def backwardOrbitRate : ℝ := 99/100

private theorem backwardOrbitRate_pos : 0<backwardOrbitRate := by norm_num [backwardOrbitRate]
private theorem backwardOrbitRate_le : backwardOrbitRate≤1 := by norm_num [backwardOrbitRate]

/-- The remainder at coordinate n after changing to exponentially weighted
backward-orbit variables. -/
def weightedBackwardRemainder (H : P→P) (n : ℕ) (z : P) : P :=
  (backwardOrbitRate^n)⁻¹ • H (backwardOrbitRate^n • z)

theorem weightedBackwardRemainder_lip {H : P→P} {r : ℝ}
    (hH : ∀ x y, ‖x‖≤r → ‖y‖≤r → ‖H x-H y‖≤(1:ℝ)/100*‖x-y‖)
    (n : ℕ) {x y : P} (hx : ‖x‖≤r) (hy : ‖y‖≤r) :
    ‖weightedBackwardRemainder H n x-weightedBackwardRemainder H n y‖≤(1:ℝ)/100*‖x-y‖ := by
  let ρ := backwardOrbitRate
  have hp : 0<ρ^n := pow_pos backwardOrbitRate_pos _
  have hp₁ : ρ^n≤1 := pow_le_one₀ backwardOrbitRate_pos.le backwardOrbitRate_le
  have hl (w : P) (hw : ‖w‖≤r) : ‖ρ^n • w‖≤r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp₁).trans hw
  change ‖(ρ^n)⁻¹ • H (ρ^n • x)-(ρ^n)⁻¹ • H (ρ^n • y)‖≤_
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  have hh := hH _ _ (hl x hx) (hl y hy)
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hh
  refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hp.le)).trans_eq ?_
  calc
    _ = ((ρ^n)⁻¹*(ρ^n))*((1:ℝ)/100)*‖x-y‖ := by ring
    _ = _ := by rw [inv_mul_cancel₀ hp.ne',one_mul]

private theorem weightedBackwardRemainder_zero {H : P→P} (h0 : H 0=0) (n : ℕ) :
    weightedBackwardRemainder H n 0=0 := by
  simp [weightedBackwardRemainder,h0]

private theorem weightedBackwardRemainder_bound {H : P→P} {r : ℝ}
    (h0 : H 0=0) (hr : 0≤r)
    (hH : ∀ x y, ‖x‖≤r → ‖y‖≤r → ‖H x-H y‖≤(1:ℝ)/100*‖x-y‖)
    (n : ℕ) {x : P} (hx : ‖x‖≤r) :
    ‖weightedBackwardRemainder H n x‖≤(1:ℝ)/100*‖x‖ := by
  have h := weightedBackwardRemainder_lip hH n hx (show ‖(0:P)‖≤r by simpa)
  simpa only [weightedBackwardRemainder_zero h0,sub_zero] using h

private def boundedBackwardRemainder (H : P→P) (r : ℝ)
    (h0 : H 0=0) (hr : 0≤r)
    (hH : ∀ x y, ‖x‖≤r → ‖y‖≤r → ‖H x-H y‖≤(1:ℝ)/100*‖x-y‖) (z : X) : X :=
  boundedOrbitOf (fun n => if ‖z n‖≤r then weightedBackwardRemainder H n (z n) else 0)
    (C:=((1:ℝ)/100)*r) (fun n => by
      change ‖(if ‖z n‖≤r then weightedBackwardRemainder H n (z n) else 0)‖≤_
      split_ifs with hn
      · exact (weightedBackwardRemainder_bound h0 hr hH n hn).trans
          (mul_le_mul_of_nonneg_left hn (by norm_num))
      · rw [norm_zero]; positivity)

private theorem boundedBackwardRemainder_apply {H : P→P} {r : ℝ} {h0 : H 0=0} {hr : 0≤r}
    {hH : ∀ x y, ‖x‖≤r → ‖y‖≤r → ‖H x-H y‖≤(1:ℝ)/100*‖x-y‖} {z : X} (hz : ‖z‖≤r) (n : ℕ) :
    boundedBackwardRemainder H r h0 hr hH z n=weightedBackwardRemainder H n (z n) := by
  change (if ‖z n‖≤r then _ else 0)=_
  rw [if_pos ((boundedOrbit_point_norm z n).trans hz)]

private def backwardCoordinate (q : ℝ) (B : E→L[ℝ] E) (x : ℝ) (z w : X) (n : ℕ) : P :=
  (n.casesOn x (fun k => (q/backwardOrbitRate)*(z k).1-q*(w (k+1)).1),
    backwardOrbitRate • (B (z (n+1)).2+(w (n+1)).2))

private theorem backwardCoordinate_norm (q : ℝ) (B : E→L[ℝ] E) (x : ℝ) (z w : X) (n : ℕ) :
    ‖backwardCoordinate q B x z w n‖≤
      max |x| (max (|q/backwardOrbitRate| * ‖z‖+|q| * ‖w‖) (‖B‖*‖z‖+‖w‖)) := by
  rw [Prod.norm_def]
  apply max_le
  · cases n with
    | zero => exact le_max_left _ _
    | succ k =>
      change ‖(q/backwardOrbitRate)*(z k).1-q*(w (k+1)).1‖≤_
      apply (norm_sub_le _ _).trans
      apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
      simp only [Real.norm_eq_abs,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((norm_fst_le (z k)).trans (boundedOrbit_point_norm _ _)) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left ((norm_fst_le (w (k+1))).trans
          (boundedOrbit_point_norm _ _)) (abs_nonneg _))
  · change ‖backwardOrbitRate • (B (z (n+1)).2+(w (n+1)).2)‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos backwardOrbitRate_pos]
    apply (mul_le_of_le_one_left (norm_nonneg _) backwardOrbitRate_le).trans
    apply (norm_add_le _ _).trans
    apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
    exact add_le_add ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_snd_le (z (n+1))).trans (boundedOrbit_point_norm _ _)) (norm_nonneg _)))
      ((norm_snd_le (w (n+1))).trans (boundedOrbit_point_norm _ _))

private def backwardUpdate (q : ℝ) (B : E→L[ℝ] E) (H : P→P) (r : ℝ)
    (h0 : H 0=0) (hr : 0≤r)
    (hH : ∀ x y, ‖x‖≤r → ‖y‖≤r → ‖H x-H y‖≤(1:ℝ)/100*‖x-y‖)
    (x : ℝ) (z : X) : X :=
  boundedOrbitOf (backwardCoordinate q B x z (boundedBackwardRemainder H r h0 hr hH z))
    (backwardCoordinate_norm q B x z (boundedBackwardRemainder H r h0 hr hH z))

private theorem backwardUpdate_pointwise {q : ℝ} {B : E→L[ℝ] E} {H : P→P} {r : ℝ}
    {h0 : H 0=0} {hr : 0≤r}
    {hH : ∀ x y, ‖x‖≤r → ‖y‖≤r → ‖H x-H y‖≤(1:ℝ)/100*‖x-y‖}
    {z : X} (hz : ‖z‖≤r) (x : ℝ) (n : ℕ) :
    backwardUpdate q B H r h0 hr hH x z n=
      (n.casesOn x (fun k => (q/backwardOrbitRate)*(z k).1-q*(weightedBackwardRemainder H (k+1) (z (k+1))).1),
       backwardOrbitRate • (B (z (n+1)).2+(weightedBackwardRemainder H (n+1) (z (n+1))).2)) := by
  change backwardCoordinate q B x z (boundedBackwardRemainder H r h0 hr hH z) n=_
  unfold backwardCoordinate
  cases n with
  | zero => rw [boundedBackwardRemainder_apply hz]; rfl
  | succ n =>
    change (_,backwardOrbitRate • (B (z (n+2)).2+
      (boundedBackwardRemainder H r h0 hr hH z (n+2)).2))=_
    simp only [boundedBackwardRemainder_apply hz]

private theorem backwardUpdate_dist {q : ℝ} {B : E→L[ℝ] E} {H : P→P} {r : ℝ}
    {h0 : H 0=0} {hr : 0≤r}
    {hH : ∀ x y, ‖x‖≤r → ‖y‖≤r → ‖H x-H y‖≤(1:ℝ)/100*‖x-y‖}
    (hq : |q| ≤ (1:ℝ)/2) (hB : ‖B‖≤(49:ℝ)/50)
    {z w : X} (hz : ‖z‖≤r) (hw : ‖w‖≤r) (x y : ℝ) :
    ‖backwardUpdate q B H r h0 hr hH x z-backwardUpdate q B H r h0 hr hH y w‖ ≤
      max |x-y| ((99:ℝ)/100*‖z-w‖) := by
  have hr' : |q/backwardOrbitRate|≤3/5 := by
    rw [abs_div,abs_of_pos backwardOrbitRate_pos,div_le_iff₀ backwardOrbitRate_pos]
    exact hq.trans (by norm_num [backwardOrbitRate])
  have hN (n : ℕ) :
      ‖weightedBackwardRemainder H n (z n)-weightedBackwardRemainder H n (w n)‖≤(1:ℝ)/100*‖z-w‖ :=
    (weightedBackwardRemainder_lip hH n ((boundedOrbit_point_norm z n).trans hz)
      ((boundedOrbit_point_norm w n).trans hw)).trans
        (mul_le_mul_of_nonneg_left (boundedOrbit_point_norm (z-w) n) (by norm_num))
  have hD (n : ℕ) : ‖z n-w n‖≤‖z-w‖ := boundedOrbit_point_norm (z-w) n
  apply boundedOrbit_norm_le
  intro n
  rw [lp.coeFn_sub,Pi.sub_apply,backwardUpdate_pointwise hz,backwardUpdate_pointwise hw,
    Prod.norm_def]
  apply max_le
  · cases n with
    | zero => exact le_max_left _ _
    | succ k =>
      apply le_trans _ (le_max_right _ _)
      let v₁ := weightedBackwardRemainder H (k+1) (z (k+1))
      let v₂ := weightedBackwardRemainder H (k+1) (w (k+1))
      change ‖(q/backwardOrbitRate)*(z k).1-q*v₁.1-((q/backwardOrbitRate)*(w k).1-q*v₂.1)‖≤_
      rw [show (q/backwardOrbitRate)*(z k).1-q*v₁.1-((q/backwardOrbitRate)*(w k).1-q*v₂.1)=
          (q/backwardOrbitRate)*((z k).1-(w k).1)-q*(v₁.1-v₂.1) by ring]
      apply (norm_sub_le _ _).trans
      simp only [Real.norm_eq_abs,abs_mul]
      have h1 : |(z k).1-(w k).1|≤‖z-w‖ :=
        (norm_fst_le (z k-w k)).trans (hD k)
      have h2 : |v₁.1-v₂.1|≤(1:ℝ)/100*‖z-w‖ :=
        (norm_fst_le (v₁-v₂)).trans (hN (k+1))
      have a := mul_le_mul hr' h1 (abs_nonneg _) (by norm_num : 0≤(3:ℝ)/5)
      have b := mul_le_mul hq h2 (abs_nonneg _) (by norm_num : 0≤(1:ℝ)/2)
      nlinarith only [a,b,norm_nonneg (z-w)]
  · apply le_trans _ (le_max_right _ _)
    let v₁ := weightedBackwardRemainder H (n+1) (z (n+1))
    let v₂ := weightedBackwardRemainder H (n+1) (w (n+1))
    change ‖backwardOrbitRate • (B (z (n+1)).2+v₁.2)-
      backwardOrbitRate • (B (w (n+1)).2+v₂.2)‖≤_
    rw [←smul_sub,show B (z (n+1)).2+v₁.2-(B (w (n+1)).2+v₂.2)=
      B ((z (n+1)).2-(w (n+1)).2)+(v₁.2-v₂.2) by rw [map_sub]; abel]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos backwardOrbitRate_pos]
    apply (mul_le_of_le_one_left (norm_nonneg _) backwardOrbitRate_le).trans
    apply (norm_add_le _ _).trans
    have h1 : ‖(z (n+1)).2-(w (n+1)).2‖≤‖z-w‖ :=
      (norm_snd_le (z (n+1)-w (n+1))).trans (hD _)
    have h2 : ‖v₁.2-v₂.2‖≤(1:ℝ)/100*‖z-w‖ :=
      (norm_snd_le (v₁-v₂)).trans (hN (n+1))
    have h3 := (B.le_opNorm _).trans (mul_le_mul hB h1 (norm_nonneg _) (by norm_num))
    linarith only [h3,h2]

private theorem backwardUpdate_zero {q : ℝ} {B : E→L[ℝ] E} {H : P→P} {r : ℝ}
    {h0 : H 0=0} {hr : 0≤r}
    {hH : ∀ x y, ‖x‖≤r → ‖y‖≤r → ‖H x-H y‖≤(1:ℝ)/100*‖x-y‖} :
    backwardUpdate q B H r h0 hr hH 0 0=0 := by
  apply lp.ext
  funext n
  rw [backwardUpdate_pointwise (show ‖(0:X)‖≤r by simpa using hr)]
  have hz (n : ℕ) : (0:X) n=0 := rfl
  cases n <;> simp [hz,weightedBackwardRemainder_zero h0]

/-- Weighted backward sequences stay in one chart ball; their unweighted
points are obtained by multiplying coordinate n by the decay rate to n. -/
def WeightedBackwardOrbit (lam : ℝ) (B : E→L[ℝ] E) (H : P→P) (r x : ℝ) (z : X) : Prop :=
  ‖z‖≤r ∧ (z 0).1=x ∧ ∀ n : ℕ, (backwardOrbitRate^n) • z n =
    diagonalOrbitMap lam B H ((backwardOrbitRate^(n+1)) • z (n+1))

private theorem weightedBackwardRemainder_decode (H : P→P) (n : ℕ) (z : P) :
    (backwardOrbitRate^n) • weightedBackwardRemainder H n z=H ((backwardOrbitRate^n) • z) := by
  rw [weightedBackwardRemainder,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ backwardOrbitRate_pos.ne'),one_smul]

private theorem backwardPhysical_iff (lam : ℝ) (hlam : lam≠0) (B : E→L[ℝ] E)
    (H : P→P) (n : ℕ) (z₀ z₁ : P) :
    (backwardOrbitRate^n) • z₀ = diagonalOrbitMap lam B H ((backwardOrbitRate^(n+1)) • z₁) ↔
      z₁.1 = (lam⁻¹/backwardOrbitRate)*z₀.1-lam⁻¹*(weightedBackwardRemainder H (n+1) z₁).1 ∧
      z₀.2 = backwardOrbitRate • (B z₁.2+(weightedBackwardRemainder H (n+1) z₁).2) := by
  let ρ := backwardOrbitRate
  let W := weightedBackwardRemainder H (n+1) z₁
  have hρ : ρ≠0 := backwardOrbitRate_pos.ne'
  have hPow : ρ^n≠0 := pow_ne_zero _ hρ
  have hH : H ((ρ^(n+1)) • z₁)= (ρ^(n+1)) • W :=
    (weightedBackwardRemainder_decode H (n+1) z₁).symm
  change (ρ^n) • z₀ = diagonalOrbitMap lam B H ((ρ^(n+1)) • z₁) ↔ _
  unfold diagonalOrbitMap
  rw [hH]
  have hF : ρ^n*z₀.1=lam*(ρ^(n+1)*z₁.1)+ρ^(n+1)*W.1 ↔
      z₁.1=(lam⁻¹/ρ)*z₀.1-lam⁻¹*W.1 := by
    have he : lam*(ρ^(n+1)*z₁.1)+ρ^(n+1)*W.1=ρ^n*(lam*ρ*z₁.1+ρ*W.1) := by rw [pow_succ]; ring
    rw [he,mul_right_inj' hPow]
    constructor
    · intro h
      field_simp
      linear_combination -h
    · intro h
      field_simp at h
      linear_combination -h
  have hS : (ρ^n) • z₀.2=B ((ρ^(n+1)) • z₁.2)+(ρ^(n+1)) • W.2 ↔
      z₀.2=ρ • (B z₁.2+W.2) := by
    rw [map_smul,←smul_add,pow_succ,←smul_smul,smul_right_inj hPow]
  constructor
  · intro hp
    exact ⟨hF.1 (congrArg Prod.fst hp),hS.1 (congrArg Prod.snd hp)⟩
  · intro hb
    exact Prod.ext (hF.2 hb.1) (hS.2 hb.2)

private theorem backwardUpdate_fixed_iff {lam : ℝ} (hlam : lam≠0) {B : E→L[ℝ] E} {H : P→P} {r : ℝ}
    {h0 : H 0=0} {hr : 0≤r}
    {hH : ∀ x y, ‖x‖≤r → ‖y‖≤r → ‖H x-H y‖≤(1:ℝ)/100*‖x-y‖}
    {z : X} (hz : ‖z‖≤r) (x : ℝ) :
    backwardUpdate lam⁻¹ B H r h0 hr hH x z=z ↔ WeightedBackwardOrbit lam B H r x z := by
  constructor
  · intro h
    have ha (n : ℕ) : backwardUpdate lam⁻¹ B H r h0 hr hH x z n=z n :=
      congrArg (fun w : X => w n) h
    have h1 : (z 0).1=x := by
      have hh := ha 0
      rw [backwardUpdate_pointwise hz] at hh
      exact (congrArg Prod.fst hh).symm
    refine ⟨hz,h1,fun n => (backwardPhysical_iff lam hlam B H n (z n) (z (n+1))).2 ?_⟩
    have h₀ := ha n
    have h₁ := ha (n+1)
    rw [backwardUpdate_pointwise hz] at h₀ h₁
    exact ⟨(congrArg Prod.fst h₁).symm,(congrArg Prod.snd h₀).symm⟩
  · rintro ⟨_,hx,ho⟩
    apply lp.ext
    funext n
    rw [backwardUpdate_pointwise hz]
    have hHere := (backwardPhysical_iff lam hlam B H n (z n) (z (n+1))).1 (ho n)
    apply Prod.ext
    · cases n with
      | zero => exact hx.symm
      | succ n =>
        exact ((backwardPhysical_iff lam hlam B H n (z n) (z (n+1))).1 (ho n)).1.symm
    · exact hHere.2.symm

/-- A prescribed expanding coordinate gives a unique exponentially weighted
backward orbit on the closed chart ball. -/
theorem existsUnique_weightedBackwardOrbit [CompleteSpace E]
    {lam : ℝ} {B : E→L[ℝ] E} {H : P→P} {r : ℝ} (hr : 0<r)
    (hlam : lam≠0) (hq : |lam⁻¹|≤(1:ℝ)/2) (hB : ‖B‖≤(49:ℝ)/50) (h0 : H 0=0)
    (hH : ∀ x y, ‖x‖≤r → ‖y‖≤r → ‖H x-H y‖≤((1:ℝ)/100)*‖x-y‖)
    {x : ℝ} (hx : |x|≤r) :
    ∃! z : X, WeightedBackwardOrbit lam B H r x z := by
  let F := backwardUpdate lam⁻¹ B H r h0 hr.le hH x
  let C := Metric.closedBall (0:X) r
  have hC : ∀ {z}, z∈C ↔ ‖z‖≤r := fun {z} => by
    rw [show C=Metric.closedBall (0:X) r from rfl,Metric.mem_closedBall,dist_zero_right]
  have hz0 : (0:X)∈C := Metric.mem_closedBall_self hr.le
  have hD : ∀ z∈C, ∀ w∈C, ‖F z-F w‖≤((99:ℝ)/100)*‖z-w‖ := by
    intro z hz w hw
    have h := backwardUpdate_dist (h0:=h0) (hr:=hr.le) (hH:=hH) hq hB
      (hC.mp hz) (hC.mp hw) x x
    rw [sub_self,abs_zero,max_eq_right (show 0≤((99:ℝ)/100)*‖z-w‖ by positivity)] at h
    exact h
  have hL : LipschitzOnWith ((99:ℝ≥0)/100) F C := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z hz w hw
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_ofNat] using hD z hz w hw
  have hM : MapsTo F C C := by
    intro z hz
    apply hC.mpr
    have h := backwardUpdate_dist (h0:=h0) (hr:=hr.le) (hH:=hH) hq hB
      (hC.mp hz) (hC.mp hz0) x 0
    simp only [backwardUpdate_zero,sub_zero] at h
    have hNorm : ((99:ℝ)/100)*‖z‖≤r :=
      (mul_le_of_le_one_left (norm_nonneg z) (by norm_num)).trans (hC.mp hz)
    exact h.trans (max_le hx hNorm)
  let f : C → C := hM.restrict F C C
  have hf : ContractingWith ((99:ℝ≥0)/100) f := ⟨by norm_num,hL.mapsToRestrict hM⟩
  letI : CompleteSpace C := Metric.isClosed_closedBall.completeSpace_coe
  letI : Nonempty C := ⟨⟨0,hz0⟩⟩
  let z := ContractingWith.fixedPoint f hf
  have hz : F z=z.val := congrArg Subtype.val hf.fixedPoint_isFixedPt
  refine ⟨z.val,(backwardUpdate_fixed_iff hlam (hC.mp z.property) x).mp hz,?_⟩
  intro w hw
  have hwC := hC.mpr hw.1
  have hfW : F w=w := (backwardUpdate_fixed_iff hlam hw.1 x).mpr hw
  have h := hD w hwC z.val z.property
  rw [hfW,hz] at h
  have hn : ‖w-z.val‖≤0 := by linarith only [h]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)

private theorem weightedBackwardOrbit_dist
    {lam : ℝ} {B : E→L[ℝ] E} {H : P→P} {r : ℝ} (hr : 0≤r)
    (hlam : lam≠0) (hq : |lam⁻¹| ≤ (1:ℝ)/2) (hB : ‖B‖≤(49:ℝ)/50) (h0 : H 0=0)
    (hH : ∀ x y, ‖x‖≤r → ‖y‖≤r → ‖H x-H y‖≤((1:ℝ)/100)*‖x-y‖)
    {x y : ℝ} {z w : X} (hz : WeightedBackwardOrbit lam B H r x z)
    (hw : WeightedBackwardOrbit lam B H r y w) :
    ‖z-w‖≤|x-y| := by
  have h := backwardUpdate_dist (h0:=h0) (hr:=hr) (hH:=hH) hq hB hz.1 hw.1 x y
  rw [(backwardUpdate_fixed_iff hlam hz.1 x).2 hz,
    (backwardUpdate_fixed_iff hlam hw.1 y).2 hw] at h
  rcases le_max_iff.mp h with a | b
  · exact a
  · have hz0 : ‖z-w‖=0 := le_antisymm (by linarith only [b]) (norm_nonneg _)
    rw [hz0]
    exact abs_nonneg _

private theorem weightedBackwardOrbit_stable_bound
    {lam : ℝ} {B : E→L[ℝ] E} {H : P→P} {r x : ℝ} {z : X} {a : ℝ}
    (hlam : lam≠0) (hB : ‖B‖≤(49:ℝ)/50) (ha : 0≤a)
    (hz : WeightedBackwardOrbit lam B H r x z)
    (hR : ∀ n, ‖weightedBackwardRemainder H n (z n)‖≤a*‖z n‖) :
    ‖(z 0).2‖≤50*a*‖z‖ := by
  let v : BoundedOrbit E := boundedOrbitOf (fun n => (z n).2)
    (fun n => (norm_snd_le (z n)).trans (boundedOrbit_point_norm z n))
  have h (n : ℕ) : ‖v n‖≤((49:ℝ)/50)*‖v‖+a*‖z‖ := by
    have hh := ((backwardPhysical_iff lam hlam B H n (z n) (z (n+1))).1 (hz.2.2 n)).2
    change ‖(z n).2‖≤_
    rw [hh,norm_smul,Real.norm_eq_abs,abs_of_pos backwardOrbitRate_pos]
    apply (mul_le_of_le_one_left (norm_nonneg _) backwardOrbitRate_le).trans
    apply (norm_add_le _ _).trans
    refine add_le_add ((B.le_opNorm _).trans (mul_le_mul hB (boundedOrbit_point_norm v _)
      (norm_nonneg _) (by norm_num))) ?_
    exact (norm_snd_le _).trans ((hR _).trans
      (mul_le_mul_of_nonneg_left (boundedOrbit_point_norm z _) ha))
  have hV := boundedOrbit_norm_le h
  have hv : ‖(z 0).2‖≤‖v‖ := boundedOrbit_point_norm v 0
  linarith only [hV,hv]

/-- In diagonal coordinates the local backward branch is a graph tangent
to the expanding axis. Every point of the graph in the prescribed chart
has a backward itinerary with uniform exponential decay. -/
theorem exists_differentiable_weighted_backward_graph [CompleteSpace E]
    {lam : ℝ} {B : E→L[ℝ] E} {H : P→P} {r : ℝ}
    (hr : 0<r) (hlam : lam≠0) (hq : |lam⁻¹| ≤ (1:ℝ)/2) (hB : ‖B‖≤(49:ℝ)/50)
    (h0 : H 0=0) (hH : ∀ x y, ‖x‖≤r → ‖y‖≤r → ‖H x-H y‖≤((1:ℝ)/100)*‖x-y‖)
    (hD : HasFDerivAt H (0 : P→L[ℝ] P) 0) :
    ∃ ψ : ℝ→E, ψ 0=0 ∧ HasDerivAt ψ 0 0 ∧ LipschitzOnWith 1 ψ (Metric.closedBall 0 r) ∧
      (∀ M≥0, (∀ z : P, ‖z‖≤r → ‖H z‖≤M*‖z‖^2) →
        ∀ x : ℝ, |x|≤r → ‖ψ x‖≤50*M*|x|^2) ∧
      (∀ x : ℝ, |x| ≤ backwardOrbitRate*r →
        let y := diagonalOrbitMap lam B H (x,ψ x)
        ‖y‖≤r → y.2=ψ y.1) ∧
      ∀ x : ℝ, |x|≤r → ∃ z : ℕ→P, z 0=(x,ψ x) ∧
        (∀ n : ℕ, z n=diagonalOrbitMap lam B H (z (n+1))) ∧
        (∀ n : ℕ, ‖z n‖≤backwardOrbitRate^n*|x|) := by
  have hEx (x : ℝ) (hx : |x|≤r) : ∃ z : X, WeightedBackwardOrbit lam B H r x z :=
    (existsUnique_weightedBackwardOrbit hr hlam hq hB h0 hH hx).exists
  let Z := fun x : ℝ => if hx : |x|≤r then (hEx x hx).choose else 0
  have hZ (x : ℝ) (hx : |x|≤r) : WeightedBackwardOrbit lam B H r x (Z x) := by
    rw [show Z x=(hEx x hx).choose by simp [Z,hx]]
    exact (hEx x hx).choose_spec
  have hZero : WeightedBackwardOrbit lam B H r 0 (0:X) := by
    apply (backwardUpdate_fixed_iff (h0:=h0) (hr:=hr.le) (hH:=hH) hlam
      (show ‖(0:X)‖≤r by simpa using hr.le) 0).mp
    exact backwardUpdate_zero
  have hNorm (x : ℝ) (hx : |x|≤r) : ‖Z x‖≤|x| := by
    have hh := weightedBackwardOrbit_dist hr.le hlam hq hB h0 hH (hZ x hx) hZero
    simpa only [sub_zero] using hh
  have hZ0 : Z 0=0 := norm_le_zero_iff.mp (by simpa using hNorm 0 (by simpa using hr.le))
  let ψ := fun x => (Z x 0).2
  have hψ0 : ψ 0=0 := by change (Z 0 0).2=0; rw [hZ0]; rfl
  refine ⟨ψ,hψ0,?_,?_,?_,?_,fun x hx => ?_⟩
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add,hψ0,smul_zero,sub_zero]
    apply isLittleO_iff.2
    intro ε hε
    have hd := hasFDerivAt_iff_isLittleO_nhds_zero.mp hD
    simp only [zero_add,h0,sub_zero,ContinuousLinearMap.zero_apply] at hd
    obtain ⟨δ,hδ,hδb⟩ := Metric.eventually_nhds_iff_ball.mp
      ((isLittleO_iff.mp hd) (show 0<ε/50 by positivity))
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (lt_min hr hδ)] with x hx
    have hx' : |x| < min r δ := by
      simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hx
    have hxR : |x|≤r := hx'.le.trans (min_le_left _ _)
    have hxD : |x|<δ := hx'.trans_le (min_le_right _ _)
    have hN := hNorm x hxR
    have hSmall (n : ℕ) :
        ‖weightedBackwardRemainder H n (Z x n)‖≤(ε/50)*‖Z x n‖ := by
      have hn : 0<backwardOrbitRate^n := pow_pos backwardOrbitRate_pos _
      have hn₁ : backwardOrbitRate^n≤1 := pow_le_one₀ backwardOrbitRate_pos.le backwardOrbitRate_le
      have hLoc : (backwardOrbitRate^n) • (Z x n)∈Metric.ball 0 δ := by
        rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hn]
        exact (((mul_le_of_le_one_left (norm_nonneg _) hn₁).trans
          (boundedOrbit_point_norm _ _)).trans hN).trans_lt hxD
      have hh := hδb _ hLoc
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hn] at hh
      rw [weightedBackwardRemainder,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
      refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hn.le)).trans_eq ?_
      calc
        _ = ((backwardOrbitRate^n)⁻¹*(backwardOrbitRate^n))*(ε/50)*‖Z x n‖ := by ring
        _ = _ := by rw [inv_mul_cancel₀ hn.ne',one_mul]
    change ‖(Z x 0).2‖≤ε*‖x‖
    have hh := weightedBackwardOrbit_stable_bound hlam hB (show 0≤ε/50 by positivity) (hZ x hxR) hSmall
    rw [Real.norm_eq_abs]
    exact (hh.trans (mul_le_mul_of_nonneg_left hN (by positivity))).trans_eq (by ring)
  · rw [lipschitzOnWith_iff_norm_sub_le]
    intro x hx y hy
    have hx' : |x|≤r := by simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hx
    have hy' : |y|≤r := by simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hy
    have hh := weightedBackwardOrbit_dist hr.le hlam hq hB h0 hH (hZ x hx') (hZ y hy')
    have h := (norm_snd_le ((Z x-Z y) 0)).trans (boundedOrbit_point_norm (Z x-Z y) 0)
    change ‖ψ x-ψ y‖≤‖Z x-Z y‖ at h
    simpa only [NNReal.coe_one,one_mul,Real.norm_eq_abs] using h.trans hh
  · intro M hM hQ x hx
    have hNormx := hNorm x hx
    have hSmall (n : ℕ) :
        ‖weightedBackwardRemainder H n (Z x n)‖≤(M*|x|) * ‖Z x n‖ := by
      have hp : 0<backwardOrbitRate^n := pow_pos backwardOrbitRate_pos _
      have hp₁ : backwardOrbitRate^n≤1 := pow_le_one₀ backwardOrbitRate_pos.le backwardOrbitRate_le
      have hPoint : ‖Z x n‖≤|x| := (boundedOrbit_point_norm _ _).trans hNormx
      have hNear : ‖(backwardOrbitRate^n) • Z x n‖≤r := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
        exact ((mul_le_of_le_one_left (norm_nonneg _) hp₁).trans hPoint).trans hx
      have hR := hQ _ hNear
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hR
      rw [weightedBackwardRemainder,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
      calc
        _ ≤ (backwardOrbitRate^n)⁻¹*(M*(backwardOrbitRate^n*‖Z x n‖)^2) :=
          mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr hp.le)
        _ = ((backwardOrbitRate^n)⁻¹*(backwardOrbitRate^n))*(backwardOrbitRate^n)*(M*‖Z x n‖^2) := by ring
        _ ≤ M*‖Z x n‖^2 := by
          rw [inv_mul_cancel₀ hp.ne',one_mul]
          exact mul_le_of_le_one_left (mul_nonneg hM (sq_nonneg _)) hp₁
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPoint hM) (norm_nonneg (Z x n))
          simpa only [pow_two,←mul_assoc] using h
    have h := weightedBackwardOrbit_stable_bound hlam hB (mul_nonneg hM (abs_nonneg _))
      (hZ x hx) hSmall
    exact (h.trans (mul_le_mul_of_nonneg_left hNormx (by positivity))).trans_eq (by ring)
  · intro x hx y hy
    let ρ := backwardOrbitRate
    have hρ := backwardOrbitRate_pos
    have hxR : |x|≤r := hx.trans (mul_le_of_le_one_left hr.le backwardOrbitRate_le)
    have hZX := hZ x hxR
    have hyR : |y.1|≤r := (norm_fst_le y).trans hy
    have hPre (n : ℕ) : ‖ρ⁻¹ • Z x n‖≤r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ)]
      calc
        _ ≤ ρ⁻¹*(ρ*r) := mul_le_mul_of_nonneg_left
          (((boundedOrbit_point_norm _ _).trans (hNorm x hxR)).trans hx) (inv_nonneg.mpr hρ.le)
        _ = _ := by rw [←mul_assoc,inv_mul_cancel₀ hρ.ne',one_mul]
    let f : ℕ→P := fun n => n.casesOn y (fun m => ρ⁻¹ • Z x m)
    let w := boundedOrbitOf f (C:=r) (fun n => by cases n with
      | zero => exact hy
      | succ n => exact hPre n)
    have hw0 : w 0=y := rfl
    have hDecode (n : ℕ) : (ρ^(n+1)) • w (n+1)=(ρ^n) • Z x n := by
      change (ρ^(n+1)) • (ρ⁻¹ • Z x n)=_
      rw [smul_smul,pow_succ,mul_assoc,mul_inv_cancel₀ hρ.ne',mul_one]
    have hw : WeightedBackwardOrbit lam B H r y.1 w := by
      refine ⟨boundedOrbit_norm_le (fun n => by cases n with
        | zero => exact hy
        | succ n => exact hPre n),rfl,fun n => ?_⟩
      rw [hDecode]
      cases n with
      | zero =>
        rw [pow_zero,one_smul,hw0]
        have hz0 : Z x 0=(x,ψ x) := Prod.ext hZX.2.1 rfl
        simp only [hz0,one_smul,y]
      | succ n =>
        rw [hDecode]
        exact hZX.2.2 n
    have hEqual : w=Z y.1 := by
      have hd := weightedBackwardOrbit_dist hr.le hlam hq hB h0 hH hw (hZ y.1 hyR)
      rw [sub_self,abs_zero,norm_le_zero_iff] at hd
      exact sub_eq_zero.mp hd
    change y.2=(Z y.1 0).2
    rw [← hEqual,hw0]
  · let z := fun n => (backwardOrbitRate^n) • (Z x n)
    have hh := hZ x hx
    refine ⟨z,?_,hh.2.2,fun n => ?_⟩
    · dsimp only [z]
      rw [pow_zero,one_smul]
      exact Prod.ext hh.2.1 rfl
    · dsimp only [z]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg backwardOrbitRate_pos.le _)]
      exact mul_le_mul_of_nonneg_left ((boundedOrbit_point_norm _ _).trans (hNorm x hx))
        (pow_nonneg backwardOrbitRate_pos.le _)

#print axioms weightedBackwardRemainder_lip
#print axioms existsUnique_weightedBackwardOrbit
#print axioms exists_differentiable_weighted_backward_graph
end
end FeigenbaumTangency
