import NT.GraphTheory.LoopyGames.ScalarEnd.G0
import NT.GraphTheory.LoopyGames.ScalarEnd.G4
import NT.GraphTheory.LoopyGames.ScalarEnd.G8
import NT.GraphTheory.LoopyGames.ScalarEnd.G12
import NT.GraphTheory.LoopyGames.NumericU
import NT.GraphTheory.LoopyGames.TerminalCore

namespace KNSV
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

private theorem decodedProjection_append (A B : WireRows) :
    decodedProjection (A++B)=decodedProjection A++decodedProjection B := by
  simp [decodedProjection]

def packedG : List UPacket := [(rawsG0,packsG0),(rawsG1,packsG1),(rawsG2,packsG2),(rawsG3,packsG3),(rawsG4,packsG4),(rawsG5,packsG5),(rawsG6,packsG6),(rawsG7,packsG7),(rawsG8,packsG8),(rawsG9,packsG9),(rawsG10,packsG10),(rawsG11,packsG11),(rawsG12,packsG12),(rawsG13,packsG13),(rawsG14,packsG14)]
theorem packetsProjG : uProject finalG=decodedProjection (packedG.flatMap Prod.fst) := by
  rw [uFinalG]
  simp only [terminalUG,packedG,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    decodedProjection_append,decodeG0,decodeG1,decodeG2,decodeG3,decodeG4,decodeG5,decodeG6,decodeG7,decodeG8,decodeG9,decodeG10,decodeG11,decodeG12,decodeG13,decodeG14,List.append_assoc]
theorem packetsCheckG : ∀ C∈packedG, shardWith shardHash 32 C.1=C.2 := by
  intro C h
  simp only [packedG,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shardG0
  · exact shardG1
  · exact shardG2
  · exact shardG3
  · exact shardG4
  · exact shardG5
  · exact shardG6
  · exact shardG7
  · exact shardG8
  · exact shardG9
  · exact shardG10
  · exact shardG11
  · exact shardG12
  · exact shardG13
  · exact shardG14

end KNSV
