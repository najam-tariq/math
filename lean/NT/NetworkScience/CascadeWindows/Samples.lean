import NT.NetworkScience.CascadeWindows.Bands

open Finset Filter Set
open scoped Topology BigOperators

namespace Watts

def SignAt (L : Law) (n : ℕ) (x : ℝ) : Prop :=
  if Even n then response L x < 1 else 1 < response L x

structure Samples (L : Law) (m : ℕ) where
  values : Fin (m+1) → ℝ
  increasing : StrictMono values
  positive : ∀ i, 0 < values i
  sign : ∀ i, SignAt L i.val (values i)

theorem sign_unit_ne {L : Law} {n : ℕ} {z : ℝ} (h : SignAt L n z) :
    response L z ≠ 1 := by
  unfold SignAt at h
  split at h
  · exact h.ne
  · exact h.ne'

theorem pick_small (s : Finset ℝ) (hs : ∀ x ∈ s, 0 < x) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ ∀ x ∈ s, e < x := by
  classical
  let u := insert (1 : ℝ) s
  have hu : u.Nonempty := ⟨1,mem_insert_self _ _⟩
  have hall : ∀ x ∈ u, 0 < x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · norm_num
    · exact hs x hx
  have hmin := hall _ (min'_mem u hu)
  let e := u.min' hu / 2
  have he : e < u.min' hu := by dsimp [e]; linarith
  refine ⟨e,by dsimp [e]; positivity, he.trans_le (min'_le _ _ (mem_insert_self _ _)),?_⟩
  intro x hx
  exact he.trans_le (min'_le _ _ (mem_insert_of_mem hx))

theorem sample_tolerance {L : Law} {m : ℕ} (S : Samples L m) (s : Finset ℝ)
    (h : ∀ t ∈ s, 0 < t) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ (∀ t ∈ s, e < t) ∧
      ∀ i, e*S.values i < |response L (S.values i)-1| := by
  classical
  let f (i : Fin (m+1)) := |response L (S.values i)-1|/S.values i
  let u := s ∪ univ.image f
  have hu : ∀ t ∈ u, 0 < t := by
    intro t ht
    rcases mem_union.mp ht with ht | ht
    · exact h t ht
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (sign_unit_ne (S.sign i)))) (S.positive i)
  obtain ⟨e,he₀,he₁,he⟩ := pick_small u hu
  refine ⟨e,he₀,he₁,fun _ ht => he _ (mem_union_left _ ht),?_⟩
  intro i
  exact (lt_div_iff₀ (S.positive i)).mp (he _ (mem_union_right _ (mem_image_of_mem f (mem_univ i))))

theorem sign_preserved {L M : Law} {n : ℕ} {z : ℝ} (hz : 0 < z)
    (h : SignAt L n z) {e : ℝ} (he₀ : 0 ≤ e) (he₁ : e ≤ 1)
    (hsmall : e*z < |response L z-1|) : SignAt (mix e he₀ he₁ L M) n z := by
  have err := abs_le.mp (response_mix_error e he₀ he₁ L M hz.le)
  by_cases hn : Even n
  · simp only [SignAt,if_pos hn] at h ⊢
    rw [abs_of_neg (sub_neg.mpr h)] at hsmall
    linarith [err.2]
  · simp only [SignAt,if_neg hn] at h ⊢
    rw [abs_of_pos (sub_pos.mpr h)] at hsmall
    linarith [err.1]

noncomputable def Samples.mixKeep {L M : Law} {m : ℕ} (S : Samples L m)
    (e : ℝ) (he₀ : 0 ≤ e) (he₁ : e ≤ 1)
    (h : ∀ i, e*S.values i < |response L (S.values i)-1|) :
    Samples (mix e he₀ he₁ L M) m where
  values := S.values
  increasing := S.increasing
  positive := S.positive
  sign i := sign_preserved (S.positive i) (S.sign i) he₀ he₁ (h i)

theorem strictMono_snoc {m : ℕ} {f : Fin (m+1) → ℝ} (hf : StrictMono f)
    {z : ℝ} (hz : f (Fin.last m) < z) : StrictMono (Fin.snoc f z) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · intro hh
    exact (not_lt_of_ge (Fin.le_last j) hh).elim
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _
      rw [Fin.snoc_castSucc,Fin.snoc_last]
      exact (hf.monotone (Fin.le_last i)).trans_lt hz
    · intro hh
      rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
      exact hf hh

noncomputable def Samples.appendTwo {L : Law} {m : ℕ} (S : Samples L m)
    (hm : Even m) (z w : ℝ) (hz : S.values (Fin.last m) < z) (hw : z < w)
    (hplus : 1 < response L z) (hminus : response L w < 1) : Samples L (m+2) where
  values := Fin.snoc (Fin.snoc S.values z) w
  increasing := strictMono_snoc (strictMono_snoc S.increasing hz)
    (by simpa only [Fin.snoc_last] using hw)
  positive := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [Fin.snoc_last] using ((S.positive (Fin.last m)).trans hz).trans hw
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_castSucc,Fin.snoc_last] using (S.positive (Fin.last m)).trans hz
      · simpa only [Fin.snoc_castSucc] using S.positive j
  sign := by
    have ho : ¬ Even (m+1) := by
      rintro ⟨k,hk⟩
      obtain ⟨l,hl⟩ := hm
      omega
    have he : Even (m+2) := by
      obtain ⟨k,hk⟩ := hm
      exact ⟨k+1,by omega⟩
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [Fin.snoc_last,Fin.val_last,SignAt,if_pos he] using hminus
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last,SignAt,if_neg ho] using hplus
      · simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using S.sign j

noncomputable def baseSamples : Samples (bandLaw 8 (by decide)) 2 where
  values := ![(1/2 : ℝ),2,20]
  increasing := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at *
  positive := by intro i; fin_cases i <;> norm_num
  sign := by
    intro i
    fin_cases i
    · have h := cdf_le_one (z := 1/2) (by norm_num) 7
      change (if Even 0 then response _ (1/2) < 1 else 1 < response _ (1/2))
      rw [if_pos (by decide : Even 0),band_response]
      change (1/2 : ℝ) * cdf (1/2) 7 < 1
      linarith
    · have h := cdf_lower (z := 2) (k := 7) (by norm_num) (by decide)
      change (if Even 1 then response _ 2 < 1 else 1 < response _ 2)
      rw [if_neg (by decide : ¬Even 1),band_response]
      change (1 : ℝ) < 2*cdf 2 7
      linarith
    · change (if Even 2 then response _ 20 < 1 else 1 < response _ 20)
      rw [if_pos (by decide : Even 2),band_response]
      change (20 : ℝ)*cdf 20 7 < 1
      linarith [cdf_twenty]

theorem add_distant_sample_pair {r m : ℕ} (B : BandMixture r) (S : Samples B.law m)
    (hm : Even m) :
    ∃ C : BandMixture (r+1), Nonempty (Samples C.law (m+2)) := by
  classical
  let last := S.values (Fin.last m)
  have hlast : 0 < last := S.positive _
  have hpos : 0 < 1/(last+1) := by positivity
  obtain ⟨e,he₀,he₁,heb,hkeep⟩ := sample_tolerance S {1/(last+1)}
    (by intro t ht; simpa only [mem_singleton.mp ht] using hpos)
  have hsmall : e*(last+1) < 1 :=
    (lt_div_iff₀ (by linarith)).mp (heb _ (mem_singleton_self _))
  let z : ℝ := 2/e
  have hz : 0 < z := by dsimp [z]; positivity
  have hlz : last < z := by
    apply (lt_div_iff₀ he₀).mpr
    linarith only [hsmall,he₀]
  obtain ⟨N,hN⟩ := exists_nat_gt (4*z)
  let K := N + (B.weights.map Prod.fst).sum + 2
  have hk : 2 ≤ K := by dsimp [K]; omega
  have hnew a (ha : a ∈ B.weights) : a.1 < K := by
    have ha' := List.le_sum_of_mem (List.mem_map_of_mem (f := Prod.fst) ha)
    dsimp [K]
    omega
  let C := addBand B K hk hnew e he₀ he₁
  let S' : Samples C.law m := S.mixKeep e he₀.le he₁.le hkeep
  have hK : (4*z : ℝ) < ((K-1 : ℕ) : ℝ) := hN.trans_le (by
    exact_mod_cast (show N ≤ K-1 by dsimp [K]; omega))
  have hL := response_bounds B.law hz.le
  have hband : 3/4 < cdf z (K-1) := by
    have hratio : z/((K-1 : ℕ) : ℝ) < 1/4 :=
      (div_lt_iff₀ (by linarith)).mpr (by linarith)
    have hl := cdf_lower hz.le (show 0 < K-1 by omega)
    linarith
  have hplus : 1 < response C.law z := by
    change 1 < response (mix e he₀.le he₁.le B.law (bandLaw K hk)) z
    rw [response_mix,band_response]
    rw [← mul_assoc]
    have hez : e*z = 2 := by dsimp [z]; field_simp
    rw [hez]
    have hn := mul_nonneg (sub_nonneg.mpr he₁.le) hL.1
    linarith only [hn,hband]
  have hf := (tendsto_order.1 C.decay).2 1 (by norm_num)
  have htz : ∀ᶠ w in atTop, z < w := eventually_gt_atTop z
  obtain ⟨w,bw,hw⟩ := (hf.and htz).exists
  exact ⟨C,⟨S'.appendTwo hm z w hlz hw hplus bw⟩⟩

theorem banded_samples (r : ℕ) : ∃ B : BandMixture (r+1), Nonempty (Samples B.law (2*(r+1))) := by
  induction r with
  | zero => exact ⟨firstBand 8 (by decide),⟨baseSamples⟩⟩
  | succ r ih =>
    obtain ⟨B,⟨S⟩⟩ := ih
    have he : Even (2*(r+1)) := ⟨r+1,by omega⟩
    obtain ⟨C,hC⟩ := add_distant_sample_pair B S he
    exact ⟨C,hC⟩

theorem add_small_background {r m : ℕ} (B : BandMixture r) (S : Samples B.law m) :
    ∃ β : ℝ, ∃ hβ₀ : 0 < β, ∃ hβ₁ : β < 1,
      (∀ e ∈ B.weights, β < (1-β)*e.2) ∧
      Nonempty (Samples (withBackground B β hβ₀.le hβ₁.le) m) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < (withBackground B β hβ₀.le hβ₁.le).density t := by
  classical
  let s : Finset ℝ := B.weights.toFinset.image (fun e => e.2/(1+e.2))
  have h : ∀ t ∈ s, 0 < t := by
    intro t ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    have he' := B.pos_weights e (List.mem_toFinset.mp he)
    positivity
  obtain ⟨β,hβ₀,hβ₁,hβ,hkeep⟩ := sample_tolerance S s h
  refine ⟨β,hβ₀,hβ₁,?_,⟨S.mixKeep β hβ₀.le hβ₁.le hkeep⟩,?_⟩
  · intro e he
    have hp := B.pos_weights e he
    have hsmall := (lt_div_iff₀ (show 0 < 1+e.2 by positivity)).mp
      (hβ _ (mem_image_of_mem _ (List.mem_toFinset.mpr he)))
    linarith
  · intro t ht
    have ht₀ := ht.1
    have ho := B.law.nonneg t ⟨ht₀.le,ht.2.le⟩
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hβ₁.le) ho)
      (mul_pos hβ₀ (by change 0 < 3*t^2; positivity))

#print axioms banded_samples

end Watts
