import NT.GraphTheory.LoopyGames.ScalarEnd.Compare28

namespace KNSV

theorem uFinal_equal (k : UIndex) : tableCount uKey k finalG=tableCount uKey k finalH := by
  refine uEq_of_numericPackets 32 (by decide) packedG packedH packetsProjG packetsProjH packetsCheckG packetsCheckH ?_ k
  intro i
  fin_cases i
  · exact uMerge0
  · exact uMerge1
  · exact uMerge2
  · exact uMerge3
  · exact uMerge4
  · exact uMerge5
  · exact uMerge6
  · exact uMerge7
  · exact uMerge8
  · exact uMerge9
  · exact uMerge10
  · exact uMerge11
  · exact uMerge12
  · exact uMerge13
  · exact uMerge14
  · exact uMerge15
  · exact uMerge16
  · exact uMerge17
  · exact uMerge18
  · exact uMerge19
  · exact uMerge20
  · exact uMerge21
  · exact uMerge22
  · exact uMerge23
  · exact uMerge24
  · exact uMerge25
  · exact uMerge26
  · exact uMerge27
  · exact uMerge28
  · exact uMerge29
  · exact uMerge30
  · exact uMerge31
#print axioms uFinal_equal
end KNSV
