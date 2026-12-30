module
public import Bridge.GFIndex

public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted

set_option maxHeartbeats 30000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 2048
abbrev TestTable := ℕ → ℕ × List (ℕ × ℕ)

@[expose] def testCase (e : ExceptionalFamily) (a : ℕ) (t : TestTable) (p f : ℕ) : Prop :=
  (t (p^f)).1 ≤ (p^f)^a ∧
    Estimate (groupOrder (p^f) e) (outer e (p^f) f) (t (p^f)).1 (t (p^f)).2

instance (e : ExceptionalFamily) (a : ℕ) (t : TestTable) (p f : ℕ) :
    Decidable (testCase e a t p f) := by unfold testCase; infer_instance

theorem from_test {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hn : ∃ x y : N, ¬ Commute x y)
    (hc : ∀ g : G, (∀ b : N, Commute g (b:G)) → g = 1)
    {e : ExceptionalFamily} {a p f : ℕ} {t : TestTable} (h : Actual N e p f)
    (ok : testCase e a t p f) (hi : ∀ H : Subgroup N, H ≠ ⊤ → (p^f)^a ≤ H.index) :
    CosetIndexRepetition G :=
  certified N hn hc h ok.2 (fun H hh => ok.1.trans (hi H hh))

@[expose] def g2rows : TestTable
  | 7 => (28, [(2,8), (3,3), (7,6), (19,1), (43,1)])
  | 8 => (43, [(2,18), (3,5), (7,2), (19,1), (73,1)])
  | 9 => (76, [(2,8), (3,12), (5,2), (7,1), (13,1), (73,1)])
  | 11 => (85, [(2,6), (3,3), (5,2), (7,1), (11,6), (19,1), (37,1)])
  | 13 => (28, [(2,6), (3,3), (7,2), (13,6), (61,1), (157,1)])
  | 16 => (106, [(2,24), (3,3), (5,2), (7,1), (13,1), (17,2), (241,1)])
  | 17 => (33, [(2,10), (3,5), (7,1), (13,1), (17,6), (307,1)])
  | 19 => (58, [(2,6), (3,5), (5,2), (7,3), (19,6), (127,1)])
  | 23 => (55, [(2,8), (3,3), (7,1), (11,2), (13,2), (23,6), (79,1)])
  | 25 => (92, [(2,8), (3,3), (5,12), (7,1), (13,2), (31,1), (601,1)])
  | 27 => (75, [(2,6), (3,18), (7,2), (13,2), (19,1), (37,1), (757,1)])
  | 29 => (79, [(2,6), (3,3), (5,2), (7,2), (13,1), (29,6), (67,1), (271,1)])
  | 31 => (65, [(2,12), (3,3), (5,2), (7,2), (19,1), (31,6), (331,1)])
  | 32 => (43, [(2,30), (3,3), (7,1), (11,2), (31,2), (151,1), (331,1)])
  | 37 => (43, [(2,6), (3,5), (7,1), (19,2), (31,1), (37,6), (43,1), (67,1)])
  | 41 => (46, [(2,8), (3,3), (5,2), (7,2), (41,6), (547,1), (1723,1)])
  | 43 => (49, [(2,6), (3,3), (7,2), (11,2), (13,1), (43,6), (139,1), (631,1)])
  | 47 => (37, [(2,10), (3,3), (7,1), (23,2), (37,1), (47,6), (61,1), (103,1)])
  | 49 => (151, [(2,10), (3,3), (5,4), (7,12), (13,1), (19,1), (43,1), (181,1)])
  | 53 => (27, [(2,6), (3,7), (7,1), (13,2), (53,6), (409,1), (919,1)])
  | 59 => (49, [(2,6), (3,3), (5,2), (7,1), (29,2), (59,6), (163,1), (3541,1)])
  | 61 => (73, [(2,6), (3,3), (5,2), (7,1), (13,1), (31,2), (61,6), (97,1), (523,1)])
  | 64 => (437, [(2,36), (3,5), (5,2), (7,2), (13,2), (19,1), (37,1), (73,1), (109,1)])
  | 81 => (109, [(2,10), (3,24), (5,2), (7,1), (13,1), (41,2), (73,1), (6481,1)])
  | 243 => (78, [(2,6), (3,30), (7,1), (11,4), (13,1), (31,1), (61,2), (271,1), (4561,1)])
  | 729 => (379, [(2,8), (3,36), (5,2), (7,2), (13,2), (19,1), (37,1), (73,2), (757,1), (530713,1)])
  | 2187 => (40, [(2,6), (3,42), (7,2), (13,1), (43,1), (547,2), (1093,2), (2269,1), (368089,1)])
  | _ => (0,[])

@[expose] def g2Cases : List (ℕ × ℕ) := [(7,1),(2,3),(3,2),(11,1),(13,1),(2,4),(17,1),(19,1),(23,1),(5,2),(3,3),(29,1),(31,1),(2,5),(37,1),(41,1),(43,1),(47,1),(7,2),(53,1),(59,1),(61,1),(2,6),(3,4),(3,5),(3,6),(3,7)]

theorem g2row7 : testCase .g2 2 g2rows 7 1 := by decide +kernel
theorem g2row8 : testCase .g2 2 g2rows 2 3 := by decide +kernel
theorem g2row9 : testCase .g2 2 g2rows 3 2 := by decide +kernel
theorem g2row11 : testCase .g2 2 g2rows 11 1 := by decide +kernel
theorem g2row13 : testCase .g2 2 g2rows 13 1 := by decide +kernel
theorem g2row16 : testCase .g2 2 g2rows 2 4 := by decide +kernel
theorem g2row17 : testCase .g2 2 g2rows 17 1 := by decide +kernel
theorem g2row19 : testCase .g2 2 g2rows 19 1 := by decide +kernel
theorem g2row23 : testCase .g2 2 g2rows 23 1 := by decide +kernel
theorem g2row25 : testCase .g2 2 g2rows 5 2 := by decide +kernel
theorem g2row27 : testCase .g2 2 g2rows 3 3 := by decide +kernel
theorem g2row29 : testCase .g2 2 g2rows 29 1 := by decide +kernel
theorem g2row31 : testCase .g2 2 g2rows 31 1 := by decide +kernel
theorem g2row32 : testCase .g2 2 g2rows 2 5 := by decide +kernel
theorem g2row37 : testCase .g2 2 g2rows 37 1 := by decide +kernel
theorem g2row41 : testCase .g2 2 g2rows 41 1 := by decide +kernel
theorem g2row43 : testCase .g2 2 g2rows 43 1 := by decide +kernel
theorem g2row47 : testCase .g2 2 g2rows 47 1 := by decide +kernel
theorem g2row49 : testCase .g2 2 g2rows 7 2 := by decide +kernel
theorem g2row53 : testCase .g2 2 g2rows 53 1 := by decide +kernel
theorem g2row59 : testCase .g2 2 g2rows 59 1 := by decide +kernel
theorem g2row61 : testCase .g2 2 g2rows 61 1 := by decide +kernel
theorem g2row64 : testCase .g2 2 g2rows 2 6 := by decide +kernel
theorem g2row81 : testCase .g2 2 g2rows 3 4 := by decide +kernel
theorem g2row243 : testCase .g2 2 g2rows 3 5 := by decide +kernel
theorem g2row729 : testCase .g2 2 g2rows 3 6 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,8),(3,36),(5,2),(7,2),(13,2),(19,1),(37,1),(73,2),(757,1),(530713,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem g2row2187 : testCase .g2 2 g2rows 3 7 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,6),(3,42),(7,2),(13,1),(43,1),(547,2),(1093,2),(2269,1),(368089,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]

theorem g2rows_cover :
    ∀ p ∈ List.range 65, ∀ f ∈ List.range 8, p.Prime → 0 < f → 7 ≤ p^f →
      (p^f < 65 ∨ p = 3) → (p,f) ∈ g2Cases := by decide +kernel

theorem g2_high : ∀ j ∈ List.range 15, threshold .g2 3 65 (j+1) := by decide +kernel

#print axioms from_test
#print axioms g2rows_cover
#print axioms g2_high
end HS.Classified
