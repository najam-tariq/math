import Witness.LanfordNonlinearOrbits

namespace FeigenbaumTangency
open Set Filter Function Asymptotics
open scoped ENNReal Topology NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "P" => OrbitPoint E
local notation "X" => BoundedOrbit P

theorem stableOrbitConditions_distance {lam : ℝ} {B : E →L[ℝ] E} {H : P→P}
    {r : ℝ} (hr : 0≤r) (hlam0 : lam≠0) (hlam : |lam⁻¹|≤(49:ℝ)/50)
    (hB : ‖B‖≤(49:ℝ)/50) (h0 : H 0=0)
    (hLip : ∀ x y, ‖x‖≤r → ‖y‖≤r → ‖H x-H y‖≤((1:ℝ)/100)*‖x-y‖)
    {y t : E} {z w : X}
    (hz : StableOrbitConditions lam B H r y z) (hw : StableOrbitConditions lam B H r t w) :
    ‖z-w‖≤100*‖y-t‖ := by
  have h1 : |lam⁻¹|≤1 := hlam.trans (by norm_num)
  have hH (x : P) (hx : ‖x‖≤r) : ‖H x‖≤((1:ℝ)/100)*‖x‖ := by
    simpa only [h0,sub_zero] using hLip x 0 hx (by simpa only [norm_zero])
  let G := stableOrbitUpdate lam B H r h1 hr hH
  have hZ : G y z=z := (stableOrbitUpdate_fixed_iff hlam0 hz.1 y).mpr hz
  have hW : G t w=w := (stableOrbitUpdate_fixed_iff hlam0 hw.1 t).mpr hw
  have hG : G y w-G t w=orbitSeed (y-t) := by
    unfold G stableOrbitUpdate
    rw [map_sub]
    abel
  have h := stableOrbitUpdate_sub_le (hH:=hH) (h1:=h1) (hr:=hr) hlam hB hLip hz.1 hw.1 y
  change ‖G y z-G y w‖≤_ at h
  have hd := norm_sub_le_norm_sub_add_norm_sub (G y z) (G y w) (G t w)
  rw [hZ] at h
  rw [hG,hZ,hW] at hd
  linarith only [hd,h,orbitSeed_norm_le (y-t)]

theorem stableOrbitConditions_head_small {lam : ℝ} {B : E →L[ℝ] E} {H : P→P}
    {r : ℝ} (hlam0 : lam≠0) (hlam : |lam⁻¹|≤(49:ℝ)/50)
    {y : E} {z : X} (hz : StableOrbitConditions lam B H r y z)
    {t : ℝ} (ht : 0≤t) (hh : ∀ n, ‖H (z n)‖≤t*‖z n‖) :
    ‖(z 0).1‖≤50*t*‖z‖ := by
  let u : BoundedOrbit ℝ := boundedOrbitOf (fun n => (z n).1)
    (fun n => (norm_fst_le (z n)).trans (boundedOrbit_point_norm z n))
  have hu (n : ℕ) : u n=(z n).1 := rfl
  have hBound (n : ℕ) : ‖u n‖≤((49:ℝ)/50)*‖u‖+t*‖z‖ := by
    have he := congrArg Prod.fst (hz.2.2 n)
    change (z (n+1)).1=lam*(z n).1+(H (z n)).1 at he
    have hR : u n=lam⁻¹*(u (n+1)-(H (z n)).1) := by
      rw [hu,hu,he]
      field_simp
      ring
    rw [hR,norm_mul,Real.norm_eq_abs lam⁻¹]
    have h := norm_sub_le (u (n+1)) ((H (z n)).1)
    have h1 := boundedOrbit_point_norm u (n+1)
    have h2 := (norm_fst_le (H (z n))).trans
      ((hh n).trans (mul_le_mul_of_nonneg_left (boundedOrbit_point_norm z n) ht))
    have hB := mul_le_mul hlam (show ‖u (n+1)-(H (z n)).1‖≤‖u‖+t*‖z‖ by
      linarith only [h,h1,h2]) (norm_nonneg _) (by norm_num)
    linarith only [hB,mul_nonneg ht (norm_nonneg z)]
  have h := boundedOrbit_norm_le hBound
  have hw := boundedOrbit_point_norm u 0
  rw [hu] at hw
  linarith only [h,hw]

def diagonalOrbitMap (lam : ℝ) (B : E →L[ℝ] E) (H : P→P) (z : P) : P :=
  (lam*z.1,B z.2)+H z

/-- The small forward-bounded initial conditions form a
Lipschitz graph. If the remainder has zero derivative at
the origin, the graph is tangent there to the stable plane. -/
theorem exists_differentiable_stableGraph [CompleteSpace E]
    {lam : ℝ} {B : E →L[ℝ] E} {H : P→P} {r : ℝ}
    (hr : 0<r) (hlam0 : lam≠0) (hlam : |lam⁻¹|≤(49:ℝ)/50)
    (hB : ‖B‖≤(49:ℝ)/50) (h0 : H 0=0)
    (hLip : ∀ x y, ‖x‖≤r → ‖y‖≤r → ‖H x-H y‖≤((1:ℝ)/100)*‖x-y‖)
    (hHD : HasFDerivAt H (0 : P →L[ℝ] P) 0) :
    ∃ ψ : E→ℝ, ψ 0=0 ∧ HasFDerivAt ψ (0 : E →L[ℝ] ℝ) 0 ∧
      LipschitzOnWith 100 ψ (Metric.closedBall 0 ((1:ℝ)/100*r)) ∧
      ∀ x y, ‖y‖≤((1:ℝ)/100)*r →
        ((∀ n : ℕ, ‖((diagonalOrbitMap lam B H)^[n]) (x,y)‖≤r) ↔ x=ψ y) ∧
        (x=ψ y → ∀ n : ℕ, ‖((diagonalOrbitMap lam B H)^[n]) (x,y)‖≤(((99:ℝ)/100)^n)*r) := by
  have hE (y : E) (hy : ‖y‖≤((1:ℝ)/100)*r) : ∃ z : X, StableOrbitConditions lam B H r y z :=
    (existsUnique_stableOrbit hr hlam0 hlam hB h0 hLip hy).exists
  let Z : E→X := fun y => if h : ‖y‖≤((1:ℝ)/100)*r then (hE y h).choose else 0
  have hZ {y : E} (hy : ‖y‖≤((1:ℝ)/100)*r) : StableOrbitConditions lam B H r y (Z y) := by
    simp only [Z,dif_pos hy]
    exact (hE y hy).choose_spec
  have hZero : StableOrbitConditions lam B H r (0:E) (0:X) := by
    refine ⟨by simpa only [norm_zero] using hr.le,rfl,?_⟩
    intro n
    change (0:P)=(lam*0,B 0)+H 0
    rw [h0,map_zero,mul_zero,add_zero]
    rfl
  have hz0 : ‖(0:E)‖≤((1:ℝ)/100)*r := by rw [norm_zero]; positivity
  have hZ0 : Z 0=0 := by
    have h := stableOrbitConditions_distance hr.le hlam0 hlam hB h0 hLip (hZ hz0) hZero
    simp only [sub_zero,norm_zero,mul_zero,norm_le_zero_iff] at h
    exact h
  have hNorm {y : E} (hy : ‖y‖≤((1:ℝ)/100)*r) : ‖Z y‖≤100*‖y‖ := by
    simpa only [sub_zero] using
      stableOrbitConditions_distance hr.le hlam0 hlam hB h0 hLip (hZ hy) hZero
  let ψ : E→ℝ := fun y => (Z y 0).1
  have hψ0 : ψ 0=0 := by change (Z 0 0).1=0; rw [hZ0]; rfl
  refine ⟨ψ,hψ0,?_,?_,?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add,hψ0,sub_zero,ContinuousLinearMap.zero_apply]
    rw [isLittleO_iff]
    intro eps heps
    have hloc := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hHD)
    simp only [zero_add,h0,sub_zero,ContinuousLinearMap.zero_apply] at hloc
    have hsmall := (isLittleO_iff.mp hloc) (show 0<eps/5000 by positivity)
    obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
    filter_upwards [Metric.ball_mem_nhds (0:E)
      (lt_min (by positivity : 0<((1:ℝ)/100)*r) (by positivity : 0<δ/100))] with y hy
    have hy' : ‖y‖ < min (((1:ℝ)/100)*r) (δ/100) := by
      simpa only [Metric.mem_ball,dist_zero_right] using hy
    have hyB := ((lt_min_iff.mp hy').1).le
    have hBn : ‖Z y‖<δ := by linarith only [hNorm hyB,(lt_min_iff.mp hy').2]
    have hh (n : ℕ) : ‖H (Z y n)‖≤eps/5000*‖Z y n‖ := by
      apply hδ'
      rw [Metric.mem_ball,dist_zero_right]
      exact (boundedOrbit_point_norm _ _).trans_lt hBn
    have h := stableOrbitConditions_head_small hlam0 hlam (hZ hyB) (show 0≤eps/5000 by positivity) hh
    change ‖(Z y 0).1‖≤eps*‖y‖
    calc
      _ ≤ 50*(eps/5000)*‖Z y‖ := h
      _ ≤ 50*(eps/5000)*(100*‖y‖) := mul_le_mul_of_nonneg_left (hNorm hyB) (by positivity)
      _ = _ := by ring
  · rw [lipschitzOnWith_iff_norm_sub_le]
    intro y hy t ht
    have hy' : ‖y‖≤((1:ℝ)/100)*r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
    have ht' : ‖t‖≤((1:ℝ)/100)*r := by simpa only [Metric.mem_closedBall,dist_zero_right] using ht
    change ‖(Z y 0).1-(Z t 0).1‖≤(100:ℝ)*‖y-t‖
    have h := (norm_fst_le ((Z y-Z t) 0)).trans (boundedOrbit_point_norm _ _)
    exact h.trans (stableOrbitConditions_distance hr.le hlam0 hlam hB h0 hLip (hZ hy') (hZ ht'))
  · intro x y hy
    let f := diagonalOrbitMap lam B H
    change ((∀ n : ℕ, ‖(f^[n]) (x,y)‖≤r) ↔ x=ψ y) ∧
      (x=ψ y → ∀ n : ℕ, ‖(f^[n]) (x,y)‖≤(((99:ℝ)/100)^n)*r)
    have h := hZ hy
    have hI (hx : x=ψ y) (n : ℕ) : (f^[n]) (x,y)=Z y n := by
      have hz0' : Z y 0=(x,y) := Prod.ext hx.symm h.2.1
      induction n with
      | zero => exact hz0'.symm
      | succ n ih =>
        rw [Function.iterate_succ_apply',ih,h.2.2 n]
        rfl
    constructor
    · constructor
      · intro hBound
        let z : X := boundedOrbitOf (fun n => (f^[n]) (x,y)) hBound
        have hz : StableOrbitConditions lam B H r y z := by
          refine ⟨boundedOrbit_norm_le hBound,rfl,?_⟩
          intro n
          change (f^[n+1]) (x,y)=f ((f^[n]) (x,y))
          rw [Function.iterate_succ_apply']
        have hd := stableOrbitConditions_distance hr.le hlam0 hlam hB h0 hLip hz (hZ hy)
        have he : z=Z y := by
          rw [sub_self,norm_zero,mul_zero,norm_le_zero_iff] at hd
          exact sub_eq_zero.mp hd
        exact congrArg (fun w : X => (w 0).1) he
      · intro hx n
        rw [hI hx n]
        exact (boundedOrbit_point_norm _ _).trans h.1
    · intro hx n
      rw [hI hx n]
      apply stableOrbitConditions_exponentialDecay hlam0 hlam hB _ h n
      intro z hz
      simpa only [h0,sub_zero] using hLip z 0 hz (by simpa only [norm_zero] using hr.le)

#print axioms exists_differentiable_stableGraph

end
end FeigenbaumTangency
