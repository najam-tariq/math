import NT.DynamicalSystems.InformationDimension.WordFrequency

open Set Filter Real MeasureTheory
open scoped Topology BigOperators ENNReal

namespace FOY
noncomputable section

def finiteAverage (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, f i)/(n:ℝ)

theorem sum_range_block (f : ℕ → ℝ) (k n : ℕ) :
    (∑ i ∈ Finset.range (n*k), f i) =
      ∑ j ∈ Finset.range n, ∑ a ∈ Finset.range k, f (j*k+a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

theorem finiteAverage_mul (f : ℕ → ℝ) (k n : ℕ) :
    finiteAverage f (n*k) =
      (∑ a ∈ Finset.range k, finiteAverage (fun j => f (j*k+a)) n)/(k:ℝ) := by
  unfold finiteAverage
  rw [sum_range_block,Finset.sum_comm,Nat.cast_mul,← Finset.sum_div,div_div]

theorem finiteAverage_bounds {f : ℕ → ℝ} (hf : ∀ n, 0≤f n ∧ f n≤1) (n : ℕ) :
    0 ≤ finiteAverage f n ∧ finiteAverage f n ≤ 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hf i).1) (Nat.cast_nonneg _),?_⟩
  by_cases h : n=0
  · simp [h,finiteAverage]
  · have hn : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    apply (div_le_iff₀ hn).mpr
    have hs := Finset.sum_le_sum (s := Finset.range n)
      (f := f) (g := fun _ => (1:ℝ)) (fun i _ => (hf i).2)
    simpa using hs

theorem finiteAverage_le_gap {f : ℕ → ℝ} (hf : ∀ n, 0≤f n ∧ f n≤1) {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) :
    |finiteAverage f n - finiteAverage f m| ≤ ((n-m:ℕ):ℝ)/n := by
  let S := ∑ i ∈ Finset.range m, f i
  let Q := ∑ i ∈ Finset.range (n-m), f (m+i)
  have hsplit : (∑ i ∈ Finset.range n, f i) = S+Q := by
    have he : m+(n-m) = n := by omega
    rw [← he,Finset.sum_range_add]
  have hQ₀ : 0 ≤ Q := Finset.sum_nonneg (fun i _ => (hf (m+i)).1)
  have hQ₁ : Q ≤ ((n-m:ℕ):ℝ) := by
    simpa [Q] using (Finset.sum_le_sum (s := Finset.range (n-m))
      (f := fun i => f (m+i)) (g := fun _ => (1:ℝ)) (fun i _ => (hf (m+i)).2))
  have hM : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hN₀ : 0 < (n:ℝ) := by exact_mod_cast (hm.trans_le hmn)
  have hN := hN₀.ne'
  have he : finiteAverage f n - finiteAverage f m =
      Q/n - finiteAverage f m * (((n-m:ℕ):ℝ)/n) := by
    unfold finiteAverage
    rw [hsplit,Nat.cast_sub hmn]
    change (S+Q)/(n:ℝ) - S/m = Q/n - (S/m)*(((n:ℝ)-m)/n)
    field_simp [hM,hN]
    <;> ring
  have hd : 0≤((n-m:ℕ):ℝ)/(n:ℝ) := by positivity
  have hQA : 0≤Q/(n:ℝ) := div_nonneg hQ₀ hN₀.le
  have hQB := div_le_div_of_nonneg_right hQ₁ hN₀.le
  have hAA := mul_nonneg (finiteAverage_bounds hf m).1 hd
  have hAB := mul_le_of_le_one_left hd (finiteAverage_bounds hf m).2
  rw [he]
  exact abs_le.mpr ⟨by linarith only [hQA,hAB],by linarith only [hQB,hAA]⟩

/-- Joining the disjoint residue classes gives the sliding window averages.
The last incomplete block changes the average by at most its relative length. -/
theorem finiteAverage_of_residues {f : ℕ → ℝ} (hf : ∀ n, 0≤f n ∧ f n≤1)
    {k : ℕ} (hk : 0<k) {L : ℝ}
    (h : ∀ a<k, Tendsto (finiteAverage (fun j => f (j*k+a))) atTop (𝓝 L)) :
    Tendsto (finiteAverage f) atTop (𝓝 L) := by
  have h₁ := tendsto_finset_sum (Finset.range k) (fun a ha => h a (Finset.mem_range.mp ha))
  have h₂ := h₁.div_const (k:ℝ)
  have hk₀ : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hL : (∑ _a ∈ Finset.range k,L)/(k:ℝ) = L := by
    simp [nsmul_eq_mul,mul_comm,hk₀]
  rw [hL] at h₂
  have hmul : Tendsto (fun n : ℕ => finiteAverage f (n*k)) atTop (𝓝 L) := by
    simpa only [finiteAverage_mul] using h₂
  have hdiv : Tendsto (fun n : ℕ => n/k) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    exact ⟨b*k,fun n hn => (Nat.le_div_iff_mul_le hk).mpr hn⟩
  have hmul' := hmul.comp hdiv
  apply hmul'.congr_dist
  have hlim : Tendsto (fun n : ℕ => (k:ℝ)/n) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hlim
  filter_upwards [eventually_ge_atTop k] with n hn
  have hpos : 0<n/k := Nat.div_pos hn hk
  have hmn := Nat.div_mul_le_self n k
  have hmod : n-(n/k*k) = n%k := by
    have he := Nat.mod_add_div n k
    rw [Nat.mul_comm k (n/k)] at he
    omega
  change dist (finiteAverage f (n/k*k)) (finiteAverage f n) ≤ _
  rw [dist_comm,Real.dist_eq]
  exact (finiteAverage_le_gap hf (Nat.mul_pos hpos hk) hmn).trans
    (div_le_div_of_nonneg_right (by rw [hmod]; exact_mod_cast (Nat.mod_lt n hk).le)
      (Nat.cast_nonneg _))

/-- Every finite word has its Bernoulli frequency along almost every
sliding angular itinerary, simultaneously for all finite words. -/
theorem Params.word_frequency (P : Params) :
    ∀ᵐ x ∂P.addressLaw, ∀ w : List Bool, Tendsto
      (finiteAverage (fun j => wordHit w j x)) atTop
      (𝓝 (P.addressLaw.real (Strips.addressCylinder w))) := by
  apply ae_all_iff.mpr
  intro w
  have h : ∀ᵐ x ∂P.addressLaw, ∀ a : ℕ, Tendsto
      (finiteAverage (fun j => wordHit w (j*w.length+a) x)) atTop
      (𝓝 (P.addressLaw.real (Strips.addressCylinder w))) :=
    ae_all_iff.mpr (fun a => P.word_frequency_residue w a)
  filter_upwards [h] with x hx
  cases w with
  | nil =>
    have hu : Strips.addressCylinder [] = (univ : Set Address) := by
      ext a
      simp [Strips.addressCylinder,prefixWord]
    rw [hu,probReal_univ]
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [finiteAverage,wordHit,hu,hn',nsmul_eq_mul]
  | cons b w =>
    exact finiteAverage_of_residues (fun i => wordHit_bounds _ i x) (by simp) (fun a _ => hx a)

theorem Params.phase_word_frequency (P : Params) :
    ∀ᵐ θ ∂phaseLaw, ∀ w : List Bool, Tendsto
      (finiteAverage (fun j => wordHit w j (P.phaseAddress θ))) atTop
      (𝓝 (P.addressLaw.real (Strips.addressCylinder w))) :=
  P.phaseAddress_preserving.quasiMeasurePreserving.ae P.word_frequency

#print axioms Params.phase_word_frequency

end
end FOY
