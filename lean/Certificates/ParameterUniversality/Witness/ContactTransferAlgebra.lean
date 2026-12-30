import Witness.VelocityComparison

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

/-- Derivative of the period-two multiplier in the scaled time
coordinate, evaluated where the multiplier is minus one. -/
def contactJet (A B C D U V W Z : ℝ) :=
  B*W+A*(Z+D*U)+((1/2)*(V+B*U))*(C*B+D*(A*A))

def finiteContact (H : ℝ→ℝ→ℝ) (t x : ℝ) : ℝ :=
  let F := H t
  let v := timeVelocity H t
  let y := F x
  contactJet (deriv F x) (deriv F y) (deriv (deriv F) x) (deriv (deriv F) y)
    (v x) (v y) (deriv v x) (deriv v y)

variable {ι : Type*} {l : Filter ι}

private theorem close_product {a u v : ι→ℝ} {b : ℝ} (ha : Tendsto a l (𝓝 b))
    (hu : Tendsto (fun i => u i-v i) l (𝓝 0)) (hv : IsBoundedUnder (· ≤ ·) l (norm ∘ v)) :
    Tendsto (fun i => a i*u i-b*v i) l (𝓝 0) := by
  have hd := ha.sub_const b
  rw [sub_self] at hd
  have ht := (ha.mul hu).add (hd.zero_mul_isBoundedUnder_le hv)
  rw [mul_zero,zero_add] at ht
  exact ht.congr (fun i => by ring)

theorem contact_jet_comparison
    {A B C D U V W Z U' V' W' Z' L : ι→ℝ} {a b c d : ℝ}
    (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b))
    (hc : Tendsto C l (𝓝 c)) (hd : Tendsto D l (𝓝 d))
    (hu : Tendsto (fun i => L i*U i-U' i) l (𝓝 0))
    (hv : Tendsto (fun i => L i*V i-V' i) l (𝓝 0))
    (hw : Tendsto (fun i => L i*W i-W' i) l (𝓝 0))
    (hz : Tendsto (fun i => L i*Z i-Z' i) l (𝓝 0))
    (hu' : IsBoundedUnder (· ≤ ·) l (norm ∘ U'))
    (hv' : IsBoundedUnder (· ≤ ·) l (norm ∘ V'))
    (hw' : IsBoundedUnder (· ≤ ·) l (norm ∘ W'))
    (hz' : IsBoundedUnder (· ≤ ·) l (norm ∘ Z')) :
    Tendsto (fun i => L i*contactJet (A i) (B i) (C i) (D i) (U i) (V i) (W i) (Z i)-
      contactJet a b c d (U' i) (V' i) (W' i) (Z' i)) l (𝓝 0) := by
  have hR := ((hc.mul hb).add (hd.mul (ha.mul ha))).const_mul (1/2:ℝ)
  have hU := close_product (u:=fun i => L i*U i) ((ha.mul hd).add (hR.mul hb)) hu hu'
  have hV := close_product (u:=fun i => L i*V i) hR hv hv'
  have hW := close_product (u:=fun i => L i*W i) hb hw hw'
  have hZ := close_product (u:=fun i => L i*Z i) ha hz hz'
  have h := ((hU.add hV).add hW).add hZ
  simp only [zero_add] at h
  exact h.congr (fun i => by unfold contactJet; ring)

#print axioms contact_jet_comparison
end
end FeigenbaumTangency.LanfordFlipBox
