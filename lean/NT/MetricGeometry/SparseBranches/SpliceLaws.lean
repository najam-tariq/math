import NT.MetricGeometry.SparseBranches.BitwiseGradient

open Set MeasureTheory
open scoped BigOperators ENNReal
namespace SparseBranching
noncomputable section

def splicePair (k : ℕ) (p : BitStream×BitStream) : BitStream :=
  spliceBits p.1 p.2 k

lemma splicePair_measurable (k : ℕ) : Measurable (splicePair k) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j<k
  · simpa [splicePair,spliceBits,h] using (measurable_pi_apply j).comp
      (measurable_snd : Measurable (Prod.snd : BitStream × BitStream → BitStream))
  · simpa [splicePair,spliceBits,h] using (measurable_pi_apply j).comp
      (measurable_fst : Measurable (Prod.fst : BitStream × BitStream → BitStream))

lemma splicePair_preimage_box (k : ℕ) (I : Finset ℕ) (t : ℕ → Set Bool) :
    splicePair k ⁻¹' (Set.pi (↑I : Set ℕ) t) =
      Set.pi (↑(I.filter fun j => ¬j<k) : Set ℕ) t ×ˢ Set.pi (↑(I.filter fun j => j<k) : Set ℕ) t := by
  ext p
  constructor
  · intro hp
    change (∀ j∈(↑I : Set ℕ), splicePair k p j∈t j) at hp
    constructor
    · intro j hj
      have h := Finset.mem_filter.mp hj
      simpa [splicePair,spliceBits,h.2] using hp j h.1
    · intro j hj
      have h := Finset.mem_filter.mp hj
      simpa [splicePair,spliceBits,h.2] using hp j h.1
  · rintro ⟨h₁,h₂⟩
    change ∀ j∈(↑I : Set ℕ), splicePair k p j∈t j
    intro j hj
    by_cases hk : j<k
    · simpa [splicePair,spliceBits,hk] using h₂ j (Finset.mem_filter.mpr ⟨hj,hk⟩)
    · simpa [splicePair,spliceBits,hk] using h₁ j (Finset.mem_filter.mpr ⟨hj,hk⟩)

/-- Splicing independent bit streams preserves independence, with
the expected marginal for each retained or replaced coordinate.
In particular this allows deterministic prefix bits. -/
theorem splicePair_map_infinitePi (k : ℕ) (μ ν : ℕ → Measure Bool)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map (splicePair k) =
      Measure.infinitePi (fun j => if j<k then ν j else μ j) := by
  classical
  let w (j : ℕ) := if j<k then ν j else μ j
  letI (j : ℕ) : IsProbabilityMeasure (w j) := by
    unfold w
    split_ifs <;> infer_instance
  change _=Measure.infinitePi w
  apply Measure.eq_infinitePi
  intro I t ht
  rw [Measure.map_apply (splicePair_measurable k) (.pi I.finite_toSet.countable
      (fun j _ => ht j)),splicePair_preimage_box, Measure.prod_prod,
    Measure.infinitePi_pi μ (fun j _ => ht j),Measure.infinitePi_pi ν (fun j _ => ht j)]
  have he : (∏ j∈I, (w j) (t j))=
      ∏ j∈I, if j<k then (ν j) (t j) else (μ j) (t j) := by
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j<k <;> simp [w,hj]
  rw [he,Finset.prod_ite,mul_comm]

theorem splicePair_map_streamLaw (k : ℕ) :
    (streamLaw.prod streamLaw).map (splicePair k)=streamLaw := by
  unfold streamLaw
  simpa only [ite_self] using splicePair_map_infinitePi k
    (fun _ : ℕ => fairBit) (fun _ : ℕ => fairBit)

theorem splicePair_lintegral_streamLaw (k : ℕ) {f : BitStream→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f (splicePair k p) ∂(streamLaw.prod streamLaw))=∫⁻ b, f b ∂streamLaw := by
  calc
    _ = ∫⁻ b, f b ∂(Measure.map (splicePair k) (streamLaw.prod streamLaw)) :=
      (lintegral_map hf (splicePair_measurable k)).symm
    _ = _ := by rw [splicePair_map_streamLaw]

#print axioms splicePair_map_infinitePi
#print axioms splicePair_lintegral_streamLaw

end
end SparseBranching
