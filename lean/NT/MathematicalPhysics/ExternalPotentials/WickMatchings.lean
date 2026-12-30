import NT.MathematicalPhysics.ExternalPotentials.DiagonalEntryWick

namespace KontsevichExternal

open KontsevichPotential MvPolynomial
open scoped NNReal BigOperators

noncomputable section

variable {α β : Type*} {n : ℕ}

/-- A pair consists of a chosen occurrence and the list with it deleted. -/
def pickOccurrence : List α → List (α × List α)
  | [] => []
  | a::l => (a,l)::(pickOccurrence l).map (fun p => (p.1,a::p.2))

theorem pickOccurrence_length {l : List α} {p : α × List α}
    (hp : p ∈ pickOccurrence l) : p.2.length+1=l.length := by
  induction l generalizing p with
  | nil => simp [pickOccurrence] at hp
  | cons a l ih =>
    simp only [pickOccurrence,List.mem_cons,List.mem_map] at hp
    rcases hp with rfl | ⟨b,hb,rfl⟩
    · rfl
    · have h := ih hb
      simp only [List.length_cons]
      omega

/-- Enumerate all complete pairings, carrying occurrences and their order. -/
def pairingPlans : ℕ → List α → List (List (α × α))
  | 0,_ => []
  | _+1,[] => [[]]
  | k+1,a::l => (pickOccurrence l).flatMap
      fun p => (pairingPlans k p.2).map fun m => (a,p.1)::m

def entryWord (f : α → Fin n × Fin n) (l : List α) : Poly (Coord n) :=
  (l.map fun a => hermitianEntry (f a).1 (f a).2).prod

theorem entryWord_cons (f : α → Fin n × Fin n) (a : α) (l : List α) :
    entryWord f (a::l)=hermitianEntry (f a).1 (f a).2*entryWord f l := rfl

theorem entryDiff_entryWord (i j : Fin n) (f : α → Fin n × Fin n) (l : List α) :
    entryDiff i j (entryWord f l) = ((pickOccurrence l).map
      (fun p => if f p.1=(i,j) then entryWord f p.2 else 0)).sum := by
  induction l with
  | nil => simp [entryWord,pickOccurrence,entryDiff_one]
  | cons a l ih =>
    simp only [entryWord_cons,entryDiff_mul,ih,entryDiff_entry,pickOccurrence,
      List.map_cons,List.sum_cons,List.map_map]
    have hProd (a : α) : (f a).1=i ∧ (f a).2=j ↔ f a=(i,j) := by
      exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
    simp only [hProd]
    congr 1
    · split <;> simp_all
    · rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply,entryWord_cons]
      split <;> simp_all

def gaussianPair (lam : Fin n → ℝ≥0) (e f : Fin n × Fin n) : ℂ :=
  if f=(e.2,e.1) then entryCovariance lam e.2 e.1 else 0

private theorem sum_map_flatMap (l : List α) (g : α → List β) (f : β → ℂ) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

def pairingProduct (lam : Fin n → ℝ≥0) (f : α → Fin n × Fin n)
    (m : List (α × α)) : ℂ :=
  (m.map (fun p => gaussianPair lam (f p.1) (f p.2))).prod

theorem wick_entryWord_by_pairings (lam : Fin n → ℝ≥0) (f : α → Fin n × Fin n)
    (fuel : ℕ) (l : List α) (hl : l.length<fuel) :
    wick (coordinateVariance lam) (entryWord f l) =
      ((pairingPlans fuel l).map (pairingProduct lam f)).sum := by
  induction fuel generalizing l with
  | zero => omega
  | succ k ih =>
    cases l with
    | nil => simp [entryWord,pairingPlans,pairingProduct]
    | cons a l =>
      rw [entryWord_cons,wick_transposed_entry_at,entryDiff_entryWord,map_list_sum,
        pairingPlans,sum_map_flatMap,← List.sum_map_mul_left]
      simp only [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      have hp' := pickOccurrence_length hp
      have hk : p.2.length < k := by simp only [List.length_cons] at hl; omega
      simp only [Function.comp_def,pairingProduct,List.map_cons,List.prod_cons,List.sum_map_mul_left]
      by_cases he : f p.1=((f a).2,(f a).1)
      · simp only [gaussianPair,he,if_true]
        rw [ih _ hk]
        rfl
      · simp [gaussianPair,he]

#print axioms wick_entryWord_by_pairings

end
end KontsevichExternal
