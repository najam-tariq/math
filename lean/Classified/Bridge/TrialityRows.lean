module
public import Bridge.FieldTable

public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted
set_option maxHeartbeats 32000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 2048

@[expose] def dTrialCut : ℕ → ℕ
  | 1 => 52
  | 2 => 87
  | 3 => 58
  | 4 => 124
  | 5 => 76
  | 6 => 105
  | _ => 1

@[expose] def dTrialrows : TestTable
  | 4 => (105, [(2,24), (3,4), (5,2), (7,2), (13,2), (241,1)])
  | 8 => (38, [(2,36), (3,6), (7,2), (19,2), (37,1), (73,2), (109,1)])
  | 16 => (316, [(2,48), (3,4), (5,2), (7,2), (13,2), (17,2), (97,1), (241,2), (673,1)])
  | 32 => (100, [(2,60), (3,4), (7,2), (11,2), (13,1), (31,2), (61,1), (151,2), (331,2), (1321,1)])
  | 64 => (385, [(2,72), (3,6), (5,2), (7,2), (13,2), (19,2), (37,2), (73,2), (109,2), (433,1), (38737,1)])
  | 3 => (25, [(2,6), (3,12), (7,2), (13,2), (73,1)])
  | 9 => (121, [(2,8), (3,24), (5,2), (7,2), (13,2), (73,2), (6481,1)])
  | 27 => (43, [(2,6), (3,36), (7,2), (13,2), (19,2), (37,2), (757,2), (530713,1)])
  | 81 => (325, [(2,10), (3,48), (5,2), (7,2), (13,2), (41,2), (73,2), (97,1), (577,1), (769,1), (6481,2)])
  | 5 => (43, [(2,6), (3,4), (5,12), (7,2), (31,2), (601,1)])
  | 25 => (151, [(2,8), (3,4), (5,24), (7,2), (13,2), (31,2), (601,2), (390001,1)])
  | 7 => (40, [(2,8), (3,4), (7,12), (13,1), (19,2), (43,2), (181,1)])
  | 49 => (326, [(2,10), (3,4), (5,4), (7,24), (13,2), (19,2), (43,2), (73,1), (181,2), (193,1), (409,1)])
  | 11 => (148, [(2,6), (3,4), (5,2), (7,2), (11,12), (13,1), (19,2), (37,2), (1117,1)])
  | 13 => (27, [(2,6), (3,4), (7,2), (13,12), (61,2), (157,2), (28393,1)])
  | 17 => (35, [(2,10), (3,6), (7,2), (13,2), (17,12), (307,2), (83233,1)])
  | 19 => (82, [(2,6), (3,6), (5,2), (7,6), (13,2), (19,12), (127,2), (769,1)])
  | 23 => (75, [(2,8), (3,4), (7,2), (11,2), (13,4), (23,12), (37,1), (79,2), (7549,1)])
  | 29 => (117, [(2,6), (3,4), (5,2), (7,2), (13,2), (29,12), (37,1), (61,1), (67,2), (271,2), (313,1)])
  | 31 => (64, [(2,12), (3,4), (5,2), (7,4), (19,2), (31,12), (331,2), (922561,1)])
  | 37 => (64, [(2,6), (3,6), (7,2), (13,1), (19,2), (31,2), (37,12), (43,2), (67,2), (144061,1)])
  | 41 => (66, [(2,8), (3,4), (5,2), (7,2), (13,1), (41,12), (109,1), (547,2), (1723,2), (1993,1)])
  | 43 => (45, [(2,6), (3,4), (7,2), (11,2), (13,2), (43,12), (139,2), (631,2), (3416953,1)])
  | 47 => (38, [(2,10), (3,4), (7,2), (23,2), (37,2), (47,12), (61,2), (103,2), (1213,1), (4021,1)])
  | _ => (0,[])

@[expose] def dTrialCases : List (ℕ × ℕ) := [(2,2),(2,3),(2,4),(2,5),(2,6),(3,1),(3,2),(3,3),(3,4),(5,1),(5,2),(7,1),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1),(31,1),(37,1),(41,1),(43,1),(47,1)]

theorem dTrialrow4 : testCase .d4Twisted 4 dTrialrows 2 2 := by decide +kernel
theorem dTrialrow8 : testCase .d4Twisted 4 dTrialrows 2 3 := by decide +kernel
theorem dTrialrow16 : testCase .d4Twisted 4 dTrialrows 2 4 := by decide +kernel
theorem dTrialrow32 : testCase .d4Twisted 4 dTrialrows 2 5 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,60),(3,4),(7,2),(11,2),(13,1),(31,2),(61,1),(151,2),(331,2),(1321,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem dTrialrow64 : testCase .d4Twisted 4 dTrialrows 2 6 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,72),(3,6),(5,2),(7,2),(13,2),(19,2),(37,2),(73,2),(109,2),(433,1),(38737,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem dTrialrow3 : testCase .d4Twisted 4 dTrialrows 3 1 := by decide +kernel
theorem dTrialrow9 : testCase .d4Twisted 4 dTrialrows 3 2 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,8),(3,24),(5,2),(7,2),(13,2),(73,2),(6481,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem dTrialrow27 : testCase .d4Twisted 4 dTrialrows 3 3 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,6),(3,36),(7,2),(13,2),(19,2),(37,2),(757,2),(530713,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem dTrialrow81 : testCase .d4Twisted 4 dTrialrows 3 4 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,10),(3,48),(5,2),(7,2),(13,2),(41,2),(73,2),(97,1),(577,1),(769,1),(6481,2)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem dTrialrow5 : testCase .d4Twisted 4 dTrialrows 5 1 := by decide +kernel
theorem dTrialrow25 : testCase .d4Twisted 4 dTrialrows 5 2 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,8),(3,4),(5,24),(7,2),(13,2),(31,2),(601,2),(390001,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem dTrialrow7 : testCase .d4Twisted 4 dTrialrows 7 1 := by decide +kernel
theorem dTrialrow49 : testCase .d4Twisted 4 dTrialrows 7 2 := by decide +kernel
theorem dTrialrow11 : testCase .d4Twisted 4 dTrialrows 11 1 := by decide +kernel
theorem dTrialrow13 : testCase .d4Twisted 4 dTrialrows 13 1 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,6),(3,4),(7,2),(13,12),(61,2),(157,2),(28393,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem dTrialrow17 : testCase .d4Twisted 4 dTrialrows 17 1 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,10),(3,6),(7,2),(13,2),(17,12),(307,2),(83233,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem dTrialrow19 : testCase .d4Twisted 4 dTrialrows 19 1 := by decide +kernel
theorem dTrialrow23 : testCase .d4Twisted 4 dTrialrows 23 1 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,8),(3,4),(7,2),(11,2),(13,4),(23,12),(37,1),(79,2),(7549,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem dTrialrow29 : testCase .d4Twisted 4 dTrialrows 29 1 := by decide +kernel
theorem dTrialrow31 : testCase .d4Twisted 4 dTrialrows 31 1 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,12),(3,4),(5,2),(7,4),(19,2),(31,12),(331,2),(922561,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem dTrialrow37 : testCase .d4Twisted 4 dTrialrows 37 1 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,6),(3,6),(7,2),(13,1),(19,2),(31,2),(37,12),(43,2),(67,2),(144061,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem dTrialrow41 : testCase .d4Twisted 4 dTrialrows 41 1 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,8),(3,4),(5,2),(7,2),(13,1),(41,12),(109,1),(547,2),(1723,2),(1993,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem dTrialrow43 : testCase .d4Twisted 4 dTrialrows 43 1 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,6),(3,4),(7,2),(11,2),(13,2),(43,12),(139,2),(631,2),(3416953,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem dTrialrow47 : testCase .d4Twisted 4 dTrialrows 47 1 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,10),(3,4),(7,2),(23,2),(37,2),(47,12),(61,2),(103,2),(1213,1),(4021,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]


theorem dTrialcovered {p f : ℕ} (h : (p,f) ∈ dTrialCases) :
    testCase .d4Twisted 4 dTrialrows p f := by
  simp only [dTrialCases,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact dTrialrow4
  · exact dTrialrow8
  · exact dTrialrow16
  · exact dTrialrow32
  · exact dTrialrow64
  · exact dTrialrow3
  · exact dTrialrow9
  · exact dTrialrow27
  · exact dTrialrow81
  · exact dTrialrow5
  · exact dTrialrow25
  · exact dTrialrow7
  · exact dTrialrow49
  · exact dTrialrow11
  · exact dTrialrow13
  · exact dTrialrow17
  · exact dTrialrow19
  · exact dTrialrow23
  · exact dTrialrow29
  · exact dTrialrow31
  · exact dTrialrow37
  · exact dTrialrow41
  · exact dTrialrow43
  · exact dTrialrow47


theorem dTrialcover : ∀ p ∈ List.range 125, ∀ f ∈ List.range 8,
    p.Prime → 0 < f → firstField .d4Twisted ≤ p^f → p^f < dTrialCut f →
    (p,f) ∈ dTrialCases := by decide +kernel

theorem dTrialcheck : ∀ j ∈ List.range 15, threshold .d4Twisted 4 (dTrialCut (j+1)) (j+1) := by
  decide +kernel

theorem dTriallimits (f : ℕ) :
    dTrialCut f < 125 ∧ (8 ≤ f → dTrialCut f ≤ 2^f) := by
  by_cases hf : f < 8
  · interval_cases f <;> decide +kernel
  · have hx : dTrialCut f = 1 := by
      unfold dTrialCut
      split <;> first | rfl | omega
    rw [hx]
    exact ⟨by decide,fun he => le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 2) he)⟩

#print axioms dTrialcover
#print axioms dTrialcheck
#print axioms dTrialcovered
end HS.Classified
