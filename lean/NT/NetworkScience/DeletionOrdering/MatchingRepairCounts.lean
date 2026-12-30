import NT.NetworkScience.DeletionOrdering.MatchingRepairGeometry
import NT.NetworkScience.DeletionOrdering.WeightedRepairCounting

open Finset
open scoped Classical BigOperators
namespace Newman
noncomputable section
namespace Match

variable {A V : Type*} [Fintype A]

def stubsIn (owner : A→V) (S : Finset V) : Finset A :=
  S.biUnion (ownerStubs owner)

@[simp] lemma mem_stubsIn (owner : A→V) (S : Finset V) (a : A) :
    a∈stubsIn owner S ↔ owner a∈S := by
  simp only [stubsIn,Finset.mem_biUnion,ownerStubs,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact hv
  · intro h
    exact ⟨_,h,rfl⟩

lemma stubsIn_card_le (owner : A→V) (S : Finset V) {D : ℕ}
    (hD : ∀ v,(ownerStubs owner v).card≤D) :
    (stubsIn owner S).card≤S.card*D := calc
  _ ≤ ∑ v ∈ S,(ownerStubs owner v).card := Finset.card_biUnion_le
  _ ≤ ∑ _v ∈ S,D := Finset.sum_le_sum (fun v _ => hD v)
  _ = _ := by simp

def repairOptions (owner : A→V) (p : Bare A) (a : A) : Finset A :=
  Finset.univ.filter (fun c => Repairable owner p a c)

@[simp] lemma mem_repairOptions (owner : A→V) (p : Bare A) (a c : A) :
    c∈repairOptions owner p a ↔ Repairable owner p a c := by simp [repairOptions]

theorem repairOptions_card_ge (owner : A→V) (p : Bare A) (a : A) {D K : ℕ}
    (hD : ∀ v,(ownerStubs owner v).card≤D) (hK : defectCount owner p≤K) :
    Fintype.card A-(K+4*(D+1)*D)≤(repairOptions owner p a).card := by
  let Z := stubsIn owner (repairZone owner p a)
  let S := badStubs owner p ∪ (Z ∪ Z.image p.1)
  have hZ : Z.card≤2*(D+1)*D := by
    apply (stubsIn_card_le owner _ hD).trans
    apply Nat.mul_le_mul_right
    unfold repairZone
    have h := (Finset.card_union_le (nearOwners owner p (owner a)) (nearOwners owner p (owner (p.1 a)))).trans
      (Nat.add_le_add (nearOwners_card_le owner p hD _) (nearOwners_card_le owner p hD _))
    omega
  have hS : S.card≤K+4*(D+1)*D := by
    have h := (Finset.card_union_le (badStubs owner p) (Z∪Z.image p.1)).trans
      (Nat.add_le_add hK ((Finset.card_union_le Z (Z.image p.1)).trans (Nat.add_le_add hZ (Finset.card_image_le.trans hZ))))
    change S.card≤K+(2*(D+1)*D+2*(D+1)*D) at h
    convert h using 1 <;> ring
  have hsub : Finset.univ \ S ⊆ repairOptions owner p a := by
    intro c hc
    have hn := (Finset.mem_sdiff.mp hc).2
    apply (mem_repairOptions _ _ _ _).mpr
    refine ⟨fun h => hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)),?_,?_⟩
    · intro h
      exact hn (Finset.mem_union_right _ (Finset.mem_union_left _ ((mem_stubsIn _ _ _).mpr h)))
    · intro h
      exact hn (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p.1 c,(mem_stubsIn _ _ _).mpr h,p.2.involutive c⟩)))
  apply le_trans _ (Finset.card_le_card hsub)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
  omega

def reverseOptions (owner : A→V) (q : Bare A) : Finset (Σ _ : A,A) :=
  Finset.univ.sigma (fun a => stubsIn owner (nearOwners owner q (owner a)))

theorem reverseOptions_card_le (owner : A→V) (q : Bare A) {D : ℕ}
    (hD : ∀ v,(ownerStubs owner v).card≤D) :
    (reverseOptions owner q).card≤Fintype.card A*((D+1)*D) := by
  unfold reverseOptions
  rw [Finset.card_sigma]
  calc
    _ ≤ ∑ _a : A,(D+1)*D := Finset.sum_le_sum fun a _ =>
      (stubsIn_card_le owner _ hD).trans (Nat.mul_le_mul_right D (nearOwners_card_le owner q hD (owner a)))
    _ = _ := by simp

def chosenBad (owner : A→V) (fallback : A) (p : Bare A) : A :=
  if h : (badStubs owner p).Nonempty then h.choose else fallback

lemma chosenBad_spec (owner : A→V) (fallback : A) (p : Bare A) (hp : 0<defectCount owner p) :
    badStub owner p (chosenBad owner fallback p) := by
  have h : (badStubs owner p).Nonempty := Finset.card_pos.mp hp
  unfold chosenBad
  rw [dif_pos h]
  exact (Finset.mem_filter.mp h.choose_spec).2

def moveRepair (owner : A→V) (fallback : A)
    (m : Σ _ : Bare A,A) : Σ _ : Bare A,(Σ _ : A,A) :=
  let a := chosenBad owner fallback m.1
  ⟨Repairable.repaired m.1 a m.2,⟨a,m.1.1 a⟩⟩

def undoRepair (m : Σ _ : Bare A,(Σ _ : A,A)) : Σ _ : Bare A,A :=
  let c := m.1.1 m.2.1
  ⟨swapBare m.1 m.2.2 c,c⟩

lemma undo_moveRepair (owner : A→V) (fallback : A) (m : Σ _ : Bare A,A)
    (h : Repairable owner m.1 (chosenBad owner fallback m.1) m.2) :
    undoRepair (moveRepair owner fallback m)=m := by
  cases m with
  | mk p c =>
    dsimp [moveRepair,undoRepair]
    rw [h.mate_a]
    simp only [Repairable.repaired,swapBare_cancel]

/-- The repair relation bounds each positive defect stratum by the
mass of the lower strata with a size-independent constant. -/
theorem repair_kernel_level (owner : A→V) (K : A→A→ℝ) {l u : ℝ}
    (hl : 0<l) (hlu : l≤u) (hK : ∀ a b,l≤K a b ∧ K a b≤u)
    {D J : ℕ} (hD : ∀ v,(ownerStubs owner v).card≤D) (fallback : A)
    (hN : 2≤Fintype.card A) (hsize : 2*(J+4*(D+1)*D)≤Fintype.card A)
    (k : ℕ) (hk : k<J) :
    (∑ p ∈ level (defectCount owner) (k+1), kernelWeight K p) ≤
      (2*(u/l)^4*((D+1)*D:ℕ))*(∑ q ∈ lowLevels (defectCount owner) k, kernelWeight K q) := by
  let N := Fintype.card A
  let L := N-(J+4*(D+1)*D)
  let R := (u/l)^4
  let U := N*((D+1)*D)
  let w := kernelWeight K
  let d := defectCount owner
  let F (p : Bare A) := repairOptions owner p (chosenBad owner fallback p)
  let G := reverseOptions owner
  let f := moveRepair owner fallback
  have hL (p : Bare A) (hp : p∈level d (k+1)) : L≤(F p).card :=
    repairOptions_card_ge owner p _ hD (((mem_level _ _ _).mp hp).trans_le (by omega))
  have hU (q : Bare A) (_hq : q∈lowLevels d k) : (G q).card≤U :=
    reverseOptions_card_le owner q hD
  have hR : 0≤R := by dsimp [R]; positivity
  have hw (p : Bare A) : 0≤w p := (kernelWeight_pos K (fun _ _ => hl.trans_le (hK _ _).1) p).le
  have hm (m : Σ _ : Bare A,A) (hm : m∈(level d (k+1)).sigma F) :
      Repairable owner m.1 (chosenBad owner fallback m.1) m.2 :=
    (mem_repairOptions _ _ _ _).mp ((Finset.mem_sigma.mp hm).2)
  have hf (m : Σ _ : Bare A,A) (hmem : m∈(level d (k+1)).sigma F) :
      f m∈(lowLevels d k).sigma G := by
    have hh := hm m hmem
    have hd := (mem_level _ _ _).mp (Finset.mem_sigma.mp hmem).1
    have hb := chosenBad_spec owner fallback m.1 (by change 0<d m.1; omega)
    apply Finset.mem_sigma.mpr
    constructor
    · apply (mem_lowLevels _ _ _).mpr
      have hs := hh.defect_strict hb
      change d (f m).1≤k
      change d (f m).1<d m.1 at hs
      omega
    · apply Finset.mem_sigma.mpr
      exact ⟨Finset.mem_univ _,(mem_stubsIn _ _ _).mpr (hh.reverse_near hb)⟩
  have hi : Set.InjOn f ((level d (k+1)).sigma F : Set (Σ _ : Bare A,A)) := by
    intro m hm' n hn' he
    have h := congrArg undoRepair he
    rw [undo_moveRepair owner fallback m (hm m hm'), undo_moveRepair owner fallback n (hm n hn')] at h
    exact h
  have h := repair_level_bound w hw d k F G f hR hL hU hf hi (by
    intro m _
    exact kernelWeight_switch_le K hl hlu hK m.1 (m.1.1 (chosenBad owner fallback m.1)) m.2)
  let W₁ := ∑ p ∈ level d (k+1), w p
  let W₀ := ∑ q ∈ lowLevels d k, w q
  change (L:ℝ)*W₁≤(R*(U:ℝ))*W₀ at h
  have h₁ : 0≤W₁ := Finset.sum_nonneg fun p _ => hw p
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N from by dsimp [N]; omega)
  have hNL : (N:ℝ)≤2*(L:ℝ) := by
    exact_mod_cast (show N≤2*L from by dsimp [L,N] at *; omega)
  have hU' : (U:ℝ)=(N:ℝ)*(((D+1)*D:ℕ):ℝ) := by simp [U,N]
  change W₁≤(2*R*((D+1)*D:ℕ))*W₀
  apply (le_of_mul_le_mul_left ?_ hn)
  calc
    (N:ℝ)*W₁ ≤ (2*(L:ℝ))*W₁ := mul_le_mul_of_nonneg_right hNL h₁
    _ ≤ 2*((R*(U:ℝ))*W₀) := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)
    _ = _ := by rw [hU']; ring

#print axioms repairOptions_card_ge
#print axioms reverseOptions_card_le
#print axioms repair_kernel_level

end Match
end
end Newman
