import NT.NetworkScience.CascadeWindows.Mixture
import NT.NetworkScience.CascadeWindows.PivotCover

open Finset Filter Set
open scoped BigOperators Topology

namespace Watts

abbrev WeightList := List (ℕ × ℝ)

def activeMass (ws : WeightList) (n : ℕ) : ℝ :=
  ((ws.filter fun e => n < e.1).map Prod.snd).sum

def totalMass (ws : WeightList) : ℝ := (ws.map Prod.snd).sum

def Earlier (a b : ℕ × ℝ) : Prop := a.1 < b.1

def scaleBands (s : ℝ) (ws : WeightList) : WeightList :=
  ws.map fun e => (e.1,s*e.2)

def RawBands (ws : WeightList) (L : Law) : Prop :=
  ∀ n, vulnerability L (n+1) = activeMass ws n

structure BandMixture (r : ℕ) where
  law : Law
  weights : WeightList
  size : weights.length = r
  ordered : weights.Pairwise Earlier
  cut_pos : ∀ e ∈ weights, 2 ≤ e.1
  pos_weights : ∀ e ∈ weights, 0 < e.2
  masses : RawBands weights law
  decay : Tendsto (response law) atTop (𝓝 0)

theorem active_append (u v : WeightList) (n : ℕ) :
    activeMass (u++v) n = activeMass u n + activeMass v n := by
  simp [activeMass]

theorem active_cons (e : ℕ × ℝ) (ws : WeightList) (n : ℕ) :
    activeMass (e::ws) n = (if n<e.1 then e.2 else 0) + activeMass ws n := by
  by_cases h : n < e.1 <;> simp [activeMass,h]

theorem active_scale (c : ℝ) (ws : WeightList) (n : ℕ) :
    activeMass (scaleBands c ws) n = c*activeMass ws n := by
  induction ws with
  | nil => simp [scaleBands,activeMass]
  | cons e ws ih =>
    change activeMass ((e.1,c*e.2)::scaleBands c ws) n = _
    rw [active_cons,ih,active_cons]
    split <;> ring

theorem active_all {ws : WeightList} {n : ℕ} (h : ∀ e ∈ ws, n < e.1) :
    activeMass ws n = totalMass ws := by
  unfold activeMass totalMass
  rw [List.filter_eq_self.mpr]
  intro e he
  exact decide_eq_true (h e he)

theorem total_nonneg (ws : WeightList) (h : ∀ e ∈ ws, 0 ≤ e.2) : 0 ≤ totalMass ws := by
  unfold totalMass
  apply List.sum_nonneg
  intro v hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
  exact h e he

noncomputable def firstBand (K : ℕ) (hK : 2 ≤ K) : BandMixture 1 where
  law := bandLaw K hK
  weights := [(K,1)]
  size := rfl
  ordered := by simp
  cut_pos := by simp [hK]
  pos_weights := by simp
  masses := by
    intro n
    rw [vulnerability_bandLaw K hK _ (by omega),active_cons]
    have h : n+1 ≤ K ↔ n < K := by omega
    simp [h,activeMass]
  decay := band_response_decay K hK

noncomputable def addBand {r : ℕ} (B : BandMixture r) (K : ℕ) (hK : 2 ≤ K)
    (hnew : ∀ e ∈ B.weights, e.1 < K) (u : ℝ) (hu₀ : 0 < u) (hu₁ : u < 1) :
    BandMixture (r+1) where
  law := mix u hu₀.le hu₁.le B.law (bandLaw K hK)
  weights := scaleBands (1-u) B.weights ++ [(K,u)]
  size := by simp [scaleBands,B.size]
  ordered := by
    simp only [List.pairwise_append,List.pairwise_singleton,true_and]
    constructor
    · apply List.Pairwise.map
      · intro a b hab; exact hab
      · exact B.ordered
    · intro a ha b hb
      change a ∈ B.weights.map (fun e : ℕ × ℝ => (e.1,(1-u)*e.2)) at ha
      obtain ⟨q,hq,heq⟩ := List.mem_map.mp ha
      have hb' : b = (K,u) := List.mem_singleton.mp hb
      rw [← heq,hb']
      exact hnew q hq
  cut_pos := by
    intro e he
    rcases List.mem_append.mp he with ho | hn
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ho
      exact B.cut_pos a ha
    · have hh := List.mem_singleton.mp hn
      simpa [hh] using hK
  pos_weights := by
    intro e he
    rcases List.mem_append.mp he with ho | hn
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ho
      exact mul_pos (sub_pos.mpr hu₁) (B.pos_weights a ha)
    · have hh := List.mem_singleton.mp hn
      simpa [hh] using hu₀
  masses := by
    intro n
    rw [vulnerability_mix,B.masses,vulnerability_bandLaw K hK _ (by omega),
      active_append,active_scale,active_cons]
    have h : n+1 ≤ K ↔ n < K := by omega
    simp only [h,activeMass,List.filter_nil,List.map_nil,List.sum_nil,add_zero]
    split <;> ring
  decay := mix_response_decay u hu₀.le hu₁.le B.decay (band_response_decay K hK)

/-- The final background is the same cubic density as in the two-band witness. -/
noncomputable def withBackground {r : ℕ} (B : BandMixture r) (β : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) : Law :=
  mix β hβ₀ hβ₁ B.law backgroundLaw

noncomputable def bgNumer (n : ℕ) : ℝ := (n : ℝ)/((n : ℝ)+1)^3

theorem bgNumer_bounds (n : ℕ) : 0 ≤ bgNumer n ∧ bgNumer n ≤ 1 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpow : (n : ℝ)+1 ≤ ((n : ℝ)+1)^3 := by
    calc
      _ = ((n : ℝ)+1)^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  unfold bgNumer
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

noncomputable def bandCoeff (ws : WeightList) (β : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)*(1-β)*activeMass ws n + β*bgNumer n - 1

theorem withBackground_coeff {r : ℕ} (B : BandMixture r) (β : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    coeff (withBackground B β hβ₀ hβ₁) = bandCoeff B.weights β := by
  funext n
  unfold coeff withBackground bandCoeff bgNumer
  rw [vulnerability_mix,B.masses,vulnerability_backgroundLaw _ (by omega)]
  push_cast
  ring

theorem PlateauCover.congr_above {b c : ℕ → ℝ} {a : ℕ} {ks : List ℕ}
    (h : PlateauCover b a ks) (he : ∀ n ≥ a, b n = c n) : PlateauCover c a ks := by
  induction h with
  | nil ht =>
    exact .nil (fun n hn => (he n hn ▸ ht n hn))
  | @cons a k ks hak hmn hr ih =>
    refine .cons hak ?_ (ih (fun n hn => he n (hak.le.trans hn)))
    intro m hm n hn hmn'
    rw [← he m hm.1,← he n hn.1]
    exact hmn hm hn hmn'

theorem cover_from_bands (ws : WeightList) {a : ℕ} {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hcut : ∀ e ∈ ws, a < e.1) (hord : ws.Pairwise Earlier)
    (hweights : ∀ e ∈ ws, 0 < e.2 ∧ β < (1-β)*e.2) :
    PlateauCover (bandCoeff ws β) a (ws.map Prod.fst) := by
  induction ws generalizing a with
  | nil =>
    refine .nil fun n _ => ?_
    simp only [bandCoeff,activeMass,List.filter_nil,List.map_nil,List.sum_nil,mul_zero,zero_add]
    have hh := mul_le_mul_of_nonneg_left (bgNumer_bounds n).2 hβ₀
    linarith
  | cons e ws ih =>
    rw [List.map_cons]
    have hak := hcut e (List.mem_cons_self)
    have he := hweights e (List.mem_cons_self)
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hord
    have hrest := ih (a := e.1) hhead htail (fun x hx => hweights x (List.mem_cons_of_mem _ hx))
    refine .cons hak ?_ (hrest.congr_above ?_)
    · intro m hm n hn hmn
      by_cases hmn₀ : m = n
      · subst n; exact le_rfl
      have hall (i : ℕ) (hi : i < e.1) : ∀ q ∈ e::ws, i < q.1 := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hi
        · exact hi.trans (hhead _ hq)
      have hmass : e.2 ≤ totalMass (e::ws) := by
        change e.2 ≤ e.2 + totalMass ws
        have hnn := total_nonneg ws fun q hq => (hweights q (List.mem_cons_of_mem _ hq)).1.le
        linarith
      set A := (1-β)*totalMass (e::ws) with hA
      have hAβ : β < A :=
        he.2.trans_le (mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hβ₁))
      have hsub : (1 : ℝ) ≤ (n : ℝ)-(m : ℝ) := by
        have hh : ((m : ℝ)+1) ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
        linarith
      have h1 := mul_le_mul_of_nonneg_right hsub (hβ₀.trans hAβ.le)
      have h2 := mul_le_mul_of_nonneg_left (bgNumer_bounds m).2 hβ₀
      have h3 := mul_nonneg hβ₀ (bgNumer_bounds n).1
      unfold bandCoeff
      rw [active_all (hall m hm.2), active_all (hall n hn.2)]
      simp only [mul_assoc,← hA]
      linarith only [h1,h2,h3,hAβ]
    · intro n hn
      unfold bandCoeff
      rw [active_cons,if_neg (not_lt.mpr hn),zero_add]

theorem background_cover {r : ℕ} (B : BandMixture r) (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hs : ∀ e ∈ B.weights, β < (1-β)*e.2) :
    PlateauCover (coeff (withBackground B β hβ₀ hβ₁)) 1 (B.weights.map Prod.fst) := by
  rw [withBackground_coeff]
  exact cover_from_bands _ hβ₀ hβ₁
    (fun e he => B.cut_pos e he) B.ordered (fun e he => ⟨B.pos_weights e he,hs e he⟩)

#print axioms cover_from_bands

end Watts
