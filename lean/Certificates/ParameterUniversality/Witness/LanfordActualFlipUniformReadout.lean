import Witness.LanfordFlipReferenceWitness
import Witness.LanfordFlipUniformValues
import Witness.LanfordPhysicalFullFirstNew

namespace FeigenbaumTangency.LanfordFlipBox

open Set Filter
open scoped Topology
noncomputable section

/-- The fixed signed family used in the physical result approximates
the verified reference uniformly in value on the flip amplitude
interval and on every compact old-space interval away from the tip.
This is the value half of the finite-depth flip transfer. -/
theorem actual_uniform_on_flip_rectangle {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c)
    {J : Set ℝ} (hJ : IsCompact J) (hOld : J⊆Ioo (-1:ℝ) 1) (hAway : ∀ x∈J, x≠0) :
    ∀ ε>0, ∀ᶠ n in atTop, ∀ s∈Icc (14/100:ℝ) (16/100), ∀ x∈J,
      |finiteNormalizedTimeReturn G (n+32) (-(g.trialAmplitude c s)*((Real.sqrt g.lam)⁻¹)^n) x -
        lanfordRealCoeffMap (g.orbit 32 s) x|≤ε := by
  let I := Icc (14/100:ℝ) (16/100)
  have hI : IsCompact I := isCompact_Icc
  have hSub : I⊆Ioc (0:ℝ) (5/12) := fun _ h =>
    ⟨(by norm_num : (0:ℝ)<14/100).trans_le h.1,h.2.trans (by norm_num)⟩
  have hSub' : I⊆Icc (8923/100000:ℝ) (2057/5000) := by
    apply Icc_subset_Icc <;> norm_num
  have hStep := (lanford_full_bulk_reference.mono hSub' g hp hn).1
  have hLim := (g.actual_moving_itinerary hp hn (N:=32) hI hSub hc D.width_pos
    D.match_local D.local_prefix hStep (-1) (by norm_num)).1 32 le_rfl
  let U : Set (WienerCoeffs×ℝ) := {z | |z.2|<1}
  let V : WienerCoeffs×ℝ→ℝ := fun z => lanfordRealCoeffMap z.1 z.2
  let P : ℝ×ℝ→WienerCoeffs×ℝ := fun z => (g.orbit 32 z.1,z.2)
  have hV : ContinuousOn V U := fun z hz =>
    (lanford_coefficient_map_joint_continuousAt z.1 hz).continuousWithinAt
  have hP : ContinuousOn P (I×ˢJ) :=
    ((reference_orbit_continuous g hp hn).comp continuous_fst.continuousOn (fun z hz => hz.1)).prodMk
      continuous_snd.continuousOn
  have hPU : MapsTo P (I×ˢJ) U := fun z hz => abs_lt.mpr (hOld hz.2)
  have hC : ContinuousOn (fun z : ℝ×ℝ => lanfordRealCoeffMap (g.orbit 32 z.1) z.2) (I×ˢJ) :=
    hV.comp' (f:=P) hP hPU
  simpa only [neg_one_mul] using hLim.uniform_rectangle hI hJ
    (hOld.trans Ioo_subset_Icc_self) hAway hC

#print axioms actual_uniform_on_flip_rectangle
end
end FeigenbaumTangency.LanfordFlipBox
