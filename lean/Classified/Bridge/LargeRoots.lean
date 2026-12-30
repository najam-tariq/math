module

public import Bridge.OrbitDifference
public import CFSG.LieType.Ree.LargeReeRootInvolution
public import CFSG.LieType.Ree.LargeReeTorusRootForms
public import CFSG.LieType.Chevalley.EvenRootCommutatorF4
public import CFSG.LieType.Ree.FixedBruhatDecomposition

public import CFSG.LieType.Ree.LargeReeInvolutionCentralizersCentral

public noncomputable section
namespace HS.Classified.Large
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LieType.Ree CFSG.LieType.Ree.ReeTag CFSG.LieType.Ree.LargeReeCover
open CFSG.LieType.Chevalley.RootOps
open CFSG.LieType.Ree.LargeReeInvolution
open scoped commutatorElement

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

abbrev rt (i : ℕ) := orbitCertRoot Tag.F4 i
abbrev Pair := ℕ × ℕ

abbrev Rule (i j : ℕ) (L : List (ℕ × ℕ × ℕ)) : Prop :=
  24 ≤ i ∧ i ≤ 47 ∧ 24 ≤ j ∧ j ≤ 47 ∧ i ≠ j ∧
  (f4OddCommutatorFactors.lookup (i, j)).getD [] = L

abbrev OK (r : Pair) : Prop :=
  Rule r.1 r.2 [] ∧ (∀ i : Fin 4, F4.dualRoot (rt r.1) i = rt r.2 i) ∧
  (∀ i : Fin 4, F4.dualRoot (rt r.2) i = rt r.1 i) ∧
  F4.quadForm (rt r.1) = 4 ∧ F4.quadForm (rt r.2) = 2

abbrev Sep (r s : Pair) : Prop :=
  Rule r.1 s.1 [] ∧ Rule r.1 s.2 [] ∧ Rule r.2 s.1 [] ∧ Rule r.2 s.2 []

abbrev Z : Pair := (47, 44)
abbrev A (i : Fin 2) : Pair := if i = 0 then (39,36) else (46,43)
abbrev B (i : Fin 2) : Pair := if i = 0 then (40,31) else (33,24)

abbrev Meets (r s : Pair) : Prop :=
  Rule r.1 s.1 [(1,1,Z.1)] ∧ Rule r.1 s.2 [] ∧ Rule r.2 s.1 [] ∧ Rule r.2 s.2 [(1,1,Z.2)]

theorem Z_ok : OK Z := by (unfold OK; refine ⟨by decide +kernel, ?_, ?_, by decide +kernel, by decide +kernel⟩ <;> intro j <;> fin_cases j <;> decide +kernel)
theorem A_ok (i : Fin 2) : OK (A i) := by fin_cases i <;> (unfold OK; refine ⟨by decide +kernel, ?_, ?_, by decide +kernel, by decide +kernel⟩ <;> intro j <;> fin_cases j <;> decide +kernel)
theorem B_ok (i : Fin 2) : OK (B i) := by fin_cases i <;> (unfold OK; refine ⟨by decide +kernel, ?_, ?_, by decide +kernel, by decide +kernel⟩ <;> intro j <;> fin_cases j <;> decide +kernel)
theorem AZ (i : Fin 2) : Sep (A i) Z := by fin_cases i <;> decide +kernel
theorem AA : Sep (A 0) (A 1) := by decide +kernel
theorem BA0 : Sep (B 0) (A 1) := by decide +kernel
theorem BA1 : Sep (B 1) (A 0) := by decide +kernel
theorem meet (i : Fin 2) : Meets (B i) (A i) := by fin_cases i <;> decide +kernel

variable {K : Type} [Field K] [Finite K] [CharP K F4.prime] {a : ℕ}

@[expose] def P (i : ℕ) (t : K) := pinnedX F4.tag K (rt i) t

@[expose] def curve (a : ℕ) (r : Pair) (x : K) :=
  P r.1 x * P r.2 (x ^ 2 ^ a)

theorem comm {i j : ℕ} (h : Rule i j []) (x y : K) :
    Commute (P i x) (P j y) := by
  letI : CharP K 2 := ‹CharP K F4.prime›
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  have e := f4_even_positive_root_commutator_table.2.2.2.2 K i j h1 h2 h3 h4 h5 x y
  rw [h6, List.map_nil, List.prod_nil] at e
  exact commutatorElement_eq_one_iff_mul_comm.mp e

theorem bracket {i j k : ℕ} (h : Rule i j [(1,1,k)]) (x y : K) :
    ⁅P i x, P j y⁆ = P k (x*y) := by
  letI : CharP K 2 := ‹CharP K F4.prime›
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  have e := f4_even_positive_root_commutator_table.2.2.2.2 K i j h1 h2 h3 h4 h5 x y
  rw [h6] at e
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one] at e
  exact e

theorem sep (a : ℕ) {r s : Pair} (h : Sep r s) (x y : K) :
    Commute (curve a r x) (curve a s y) := by
  obtain ⟨ll,ls,sl,ss⟩ := h
  exact ((comm ll _ _).mul_right (comm ls _ _)).mul_left
    ((comm sl _ _).mul_right (comm ss _ _))

end HS.Classified.Large
