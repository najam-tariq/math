import NT.GraphTheory.LoopyGames.ScalarEnd.H0
import NT.GraphTheory.LoopyGames.ScalarEnd.H4
import NT.GraphTheory.LoopyGames.ScalarEnd.H8
import NT.GraphTheory.LoopyGames.ScalarEnd.H12
import NT.GraphTheory.LoopyGames.NumericU
import NT.GraphTheory.LoopyGames.TerminalCore

namespace KNSV
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

private theorem decodedProjection_append (A B : WireRows) :
    decodedProjection (A++B)=decodedProjection A++decodedProjection B := by
  simp [decodedProjection]

def packedH : List UPacket := [(rawsH0,packsH0),(rawsH1,packsH1),(rawsH2,packsH2),(rawsH3,packsH3),(rawsH4,packsH4),(rawsH5,packsH5),(rawsH6,packsH6),(rawsH7,packsH7),(rawsH8,packsH8),(rawsH9,packsH9),(rawsH10,packsH10),(rawsH11,packsH11),(rawsH12,packsH12),(rawsH13,packsH13),(rawsH14,packsH14)]
theorem packetsProjH : uProject finalH=decodedProjection (packedH.flatMap Prod.fst) := by
  rw [uFinalH]
  simp only [terminalUH,packedH,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    decodedProjection_append,decodeH0,decodeH1,decodeH2,decodeH3,decodeH4,decodeH5,decodeH6,decodeH7,decodeH8,decodeH9,decodeH10,decodeH11,decodeH12,decodeH13,decodeH14,List.append_assoc]
theorem packetsCheckH : ∀ C∈packedH, shardWith shardHash 32 C.1=C.2 := by
  intro C h
  simp only [packedH,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shardH0
  · exact shardH1
  · exact shardH2
  · exact shardH3
  · exact shardH4
  · exact shardH5
  · exact shardH6
  · exact shardH7
  · exact shardH8
  · exact shardH9
  · exact shardH10
  · exact shardH11
  · exact shardH12
  · exact shardH13
  · exact shardH14


end KNSV
