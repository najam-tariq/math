import NT.NetworkScience.DeletionOrdering.WeightedTwoPairs
import NT.NetworkScience.DeletionOrdering.SimpleGraphMatchings

open Finset
open scoped Classical BigOperators
namespace Newman
noncomputable section
namespace Match

variable {A V : Type*} [Fintype A] [Fintype V]

def ownerStubs (owner : A→V) (v : V) : Finset A :=
  Finset.univ.filter (fun a => owner a=v)

@[simp] lemma mem_ownerStubs (owner : A→V) (a : A) (v : V) :
    a∈ownerStubs owner v ↔ owner a=v := by simp [ownerStubs]

def badStub (owner : A→V) (p : Bare A) (a : A) : Prop :=
  owner (p.1 a)=owner a ∨
    ∃ x, x≠a ∧ owner x=owner a ∧ owner (p.1 x)=owner (p.1 a)

def badStubs (owner : A→V) (p : Bare A) : Finset A :=
  Finset.univ.filter (badStub owner p)

def defectCount (owner : A→V) (p : Bare A) : ℕ :=
  (badStubs owner p).card

theorem defectCount_zero_iff (owner : A→V) (p : Bare A) :
    defectCount owner p=0 ↔ OneType.IsSimpleMatching owner p := by
  rw [defectCount,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  simp only [badStubs,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    refine ⟨fun a ha => h a (Or.inl ha),?_⟩
    intro a x ha hm
    by_contra hn
    exact h a (Or.inr ⟨x,Ne.symm hn,ha.symm,hm.symm⟩)
  · intro h a ha
    rcases ha with hl|⟨x,hx,ho,hm⟩
    · exact h.loopless a hl
    · exact hx (h.noParallel x a ho hm)

lemma restrictedWeight_eq_if (K : A→A→ℝ) (P : Bare A→Prop) :
    restrictedWeight K P=∑ p, if P p then kernelWeight K p else 0 := by
  unfold restrictedWeight matchingSet
  rw [Finset.sum_filter]

lemma restrictedWeight_cover {T : Type*} (K : A→A→ℝ) (hK : ∀ a b,0<K a b)
    (P : Bare A→Prop) (S : Finset T) (Q : T→Bare A→Prop)
    (hPQ : ∀ p, P p → ∃ i∈S, Q i p) :
    restrictedWeight K P≤∑ i ∈ S, restrictedWeight K (Q i) := by
  simp only [restrictedWeight_eq_if]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro p _
  have h0 : ∀ i:T, 0≤ (if Q i p then kernelWeight K p else 0) := by
    intro i
    split_ifs
    · exact (kernelWeight_pos K hK p).le
    · rfl
  by_cases h : P p
  · obtain ⟨i,hi,hiQ⟩ := hPQ p h
    simpa only [if_pos h,if_pos hiQ] using
      (Finset.single_le_sum (f := fun i => if Q i p then kernelWeight K p else 0) (fun i _ => h0 i) hi)
  · simpa only [if_neg h] using Finset.sum_nonneg (fun i _ => h0 i)

lemma restrictedWeight_or_le (K : A→A→ℝ) (hK : ∀ a b,0<K a b)
    (P Q : Bare A→Prop) :
    restrictedWeight K (fun p => P p ∨ Q p)≤restrictedWeight K P+restrictedWeight K Q := by
  simp only [restrictedWeight_eq_if,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : P p <;> by_cases hq : Q p <;>
    simp [hp,hq,(kernelWeight_pos K hK p).le]

lemma loopWeight_le (owner : A→V) (K : A→A→ℝ) {l u : ℝ}
    (hl : 0<l) (hlu : l≤u) (hK : ∀ a b,l≤K a b ∧ K a b≤u)
    (hN : 2≤Fintype.card A) {D : ℕ} (hD : ∀ v,(ownerStubs owner v).card≤D) (a : A) :
    restrictedWeight K (fun p => owner (p.1 a)=owner a) ≤
      (D:ℝ)*(2*(u/l)^4/(Fintype.card A:ℝ))*totalKernelWeight K := by
  let L := 2*(u/l)^4/(Fintype.card A:ℝ)
  let W := totalKernelWeight K
  have hpos : ∀ a b,0<K a b := fun a b => hl.trans_le (hK a b).1
  have hc := restrictedWeight_cover K hpos (fun p => owner (p.1 a)=owner a)
    (ownerStubs owner (owner a)) (fun b p => p.1 a=b)
    (fun p hp => ⟨p.1 a,(mem_ownerStubs _ _ _).mpr hp,rfl⟩)
  have he (b : A) : restrictedWeight K (fun p : Bare A => p.1 a=b) =
      partnerWeight K (fun _ => True) a b := by
    simp [restrictedWeight_eq_if,partnerWeight]
  simp only [he] at hc
  have hn : 0≤L*W := mul_nonneg (by dsimp [L]; positivity) (restrictedWeight_nonneg K hpos _)
  have hD' : ((ownerStubs owner (owner a)).card:ℝ)≤D := by exact_mod_cast hD (owner a)
  calc
    _ ≤ _ := hc
    _ ≤ ∑ _b ∈ ownerStubs owner (owner a), L*W :=
      Finset.sum_le_sum fun b _ => onePairWeight_le K hl hlu hK hN a b
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right hD' hn

def hasParallelNonloop (owner : A→V) (p : Bare A) (a : A) : Prop :=
  owner (p.1 a)≠owner a ∧ ∃ x, x≠a ∧ owner x=owner a ∧ owner (p.1 x)=owner (p.1 a)

theorem parallelWeight_le (owner : A→V) (K : A→A→ℝ) {l u : ℝ}
    (hl : 0<l) (hlu : l≤u) (hK : ∀ a b,l≤K a b ∧ K a b≤u)
    (hN : 6≤Fintype.card A) {D : ℕ} (hD : ∀ v,(ownerStubs owner v).card≤D) (a : A) :
    restrictedWeight K (fun p => hasParallelNonloop owner p a) ≤
      (Fintype.card A:ℝ)*(D:ℝ)^2*(2*(u/l)^4/(Fintype.card A:ℝ))^2*totalKernelWeight K := by
  let L := 2*(u/l)^4/(Fintype.card A:ℝ)
  let W := totalKernelWeight K
  let B := Finset.univ.filter (fun b => owner b≠owner a)
  let X := (ownerStubs owner (owner a)).erase a
  let Y (b : A) := (ownerStubs owner (owner b)).erase b
  let P (b : A) (p : Bare A) := p.1 a=b ∧ ∃ x∈X, ∃ y∈Y b, p.1 x=y
  let Q (b x : A) (p : Bare A) := p.1 a=b ∧ ∃ y∈Y b, p.1 x=y
  have hpos : ∀ a b,0<K a b := fun a b => hl.trans_le (hK a b).1
  have hW : 0≤W := restrictedWeight_nonneg K hpos _
  have hLD : 0≤L^2*W := mul_nonneg (sq_nonneg L) hW
  have hc := restrictedWeight_cover K hpos (fun p => hasParallelNonloop owner p a) B P (by
    rintro p ⟨hn,x,hxa,hox,hpx⟩
    have hp : p.1 x≠p.1 a := fun h => hxa (p.1.injective h)
    exact ⟨p.1 a,by simpa [B] using hn,rfl,x,by simp [X,hxa,hox],p.1 x,by simp [Y,hp,hpx],rfl⟩)
  have hD' (v : V) : ((ownerStubs owner v).card:ℝ)≤D := by exact_mod_cast hD v
  have hX : (X.card:ℝ)≤D := by
    refine le_trans ?_ (hD' (owner a))
    exact_mod_cast Finset.card_le_card (Finset.erase_subset a (ownerStubs owner (owner a)))
  have hY (b : A) : ((Y b).card:ℝ)≤D := by
    refine le_trans ?_ (hD' (owner b))
    exact_mod_cast Finset.card_le_card (Finset.erase_subset b (ownerStubs owner (owner b)))
  have hq (b : A) (hb : b∈B) (x : A) (hx : x∈X) :
      restrictedWeight K (Q b x)≤D*(L^2*W) := by
    have hnon : owner b≠owner a := by simpa [B] using hb
    have hxa : x≠a := (Finset.mem_erase.mp hx).1
    have hox : owner x=owner a := (mem_ownerStubs _ _ _).mp (Finset.mem_erase.mp hx).2
    have hxb : x≠b := fun h => hnon (h ▸ hox)
    calc
      _ ≤ ∑ y ∈ Y b, partnerWeight K (fun p => p.1 a=b) x y :=
        restrictedWeight_cover K hpos (Q b x) (Y b) (fun y p => p.1 a=b ∧ p.1 x=y)
          (fun _ hp => ⟨_,hp.2.choose_spec.1,hp.1,hp.2.choose_spec.2⟩)
      _ ≤ ∑ _y ∈ Y b, L^2*W := Finset.sum_le_sum (fun y hy => by
        have hyb := (Finset.mem_erase.mp hy).1
        have hoy := (mem_ownerStubs _ _ _).mp (Finset.mem_erase.mp hy).2
        have hya : y≠a := fun h => hnon (h ▸ hoy.symm)
        exact twoPairWeight_le K hl hlu hK hN hxa hxb hya hyb)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hY b) hLD
  have hp (b : A) (hb : b∈B) : restrictedWeight K (P b)≤D*(D*(L^2*W)) := calc
    _ ≤ ∑ x ∈ X, restrictedWeight K (Q b x) :=
      restrictedWeight_cover K hpos (P b) X (Q b) (by
        rintro p ⟨hp,x,hx,hy⟩
        exact ⟨x,hx,hp,hy⟩)
    _ ≤ ∑ _x ∈ X, D*(L^2*W) := Finset.sum_le_sum (hq b hb)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hX (mul_nonneg (Nat.cast_nonneg _) hLD)
  have hB : (B.card:ℝ)≤Fintype.card A := by exact_mod_cast Finset.card_le_univ B
  calc
    _ ≤ _ := hc
    _ ≤ ∑ _b ∈ B, D*(D*(L^2*W)) := Finset.sum_le_sum hp
    _ ≤ (Fintype.card A:ℝ)*(D*(D*(L^2*W))) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hB (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hLD))
    _ = _ := by dsimp [L,W]; ring

lemma defectWeight_eq (owner : A→V) (K : A→A→ℝ) :
    (∑ p, (defectCount owner p:ℝ)*kernelWeight K p) =
      ∑ a, restrictedWeight K (fun p => badStub owner p a) := by
  simp only [restrictedWeight_eq_if]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rfl

/-- The total weighted bad-stub count is at most a constant times the
partition sum for every bounded-degree weighted matching law. -/
theorem defectWeight_le (owner : A→V) (K : A→A→ℝ) {l u : ℝ}
    (hl : 0<l) (hlu : l≤u) (hK : ∀ a b,l≤K a b ∧ K a b≤u)
    (hN : 6≤Fintype.card A) {D : ℕ} (hD : ∀ v,(ownerStubs owner v).card≤D) :
    (∑ p, (defectCount owner p:ℝ)*kernelWeight K p) ≤
      ((D:ℝ)*(2*(u/l)^4)+(D:ℝ)^2*(2*(u/l)^4)^2)*totalKernelWeight K := by
  let n : ℝ := Fintype.card A
  let C : ℝ := 2*(u/l)^4
  let W := totalKernelWeight K
  have hn : 0<n := by dsimp [n]; exact_mod_cast (by omega : 0<Fintype.card A)
  have hpos : ∀ a b,0<K a b := fun a b => hl.trans_le (hK a b).1
  have he (a : A) (p : Bare A) : badStub owner p a ↔
      owner (p.1 a)=owner a ∨ hasParallelNonloop owner p a := by
    unfold badStub hasParallelNonloop
    by_cases h : owner (p.1 a)=owner a <;> simp [h]
  have hb (a : A) : restrictedWeight K (fun p => badStub owner p a) ≤
      ((D:ℝ)*(C/n)+n*(D:ℝ)^2*(C/n)^2)*W := by
    simp_rw [he a]
    calc
      _ ≤ _ := restrictedWeight_or_le K hpos _ _
      _ ≤ (D:ℝ)*(C/n)*W+n*(D:ℝ)^2*(C/n)^2*W :=
        add_le_add (loopWeight_le owner K hl hlu hK (by omega) hD a)
          (parallelWeight_le owner K hl hlu hK hN hD a)
      _ = _ := by ring
  rw [defectWeight_eq]
  calc
    _ ≤ ∑ _a : A, ((D:ℝ)*(C/n)+n*(D:ℝ)^2*(C/n)^2)*W := Finset.sum_le_sum (fun a _ => hb a)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change n*(((D:ℝ)*(C/n)+n*(D:ℝ)^2*(C/n)^2)*W)=((D:ℝ)*C+(D:ℝ)^2*C^2)*W
      field_simp

#print axioms defectCount_zero_iff
#print axioms defectWeight_le

end Match
end
end Newman
