import MixedVertex73M0S07
import MixedEdgeCompletions
namespace SquareHex.MixedMoves.MixedEdge73M0S07P02
open EdgeCompletions
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
def edges0 : List (Fin 88 × Fin 88) := [(66,66),(67,67),(68,68),(69,69),(70,70),(71,71),(72,72),(73,73),(74,74),(75,75),(76,76),(77,77)]
theorem test0 : checksOption MixedVertex73M0S07.base edges0 := ofOptionCheck (by decide)
def edges1 : List (Fin 88 × Fin 88) := [(66,68),(67,69),(68,66),(69,67),(70,72),(71,73),(72,70),(73,71),(74,76),(75,77),(76,74),(77,75)]
theorem test1 : checksOption MixedVertex73M0S07.base edges1 := ofOptionCheck (by decide)
def edges2 : List (Fin 88 × Fin 88) := [(66,75),(67,74),(68,77),(69,76),(70,71),(71,70),(72,73),(73,72),(74,67),(75,66),(76,69),(77,68)]
theorem test2 : checksOption MixedVertex73M0S07.base edges2 := ofOptionCheck (by decide)
def edges3 : List (Fin 88 × Fin 88) := [(66,77),(67,76),(68,75),(69,74),(70,73),(71,72),(72,71),(73,70),(74,69),(75,68),(76,67),(77,66)]
theorem test3 : checksOption MixedVertex73M0S07.base edges3 := ofOptionCheck (by decide)
def edges4 : List (Fin 88 × Fin 88) := [(78,78),(79,79),(80,80),(81,81),(82,82),(83,83),(84,84),(85,85),(86,86),(87,87)]
theorem test4 : checksOption MixedVertex73M0S07.base edges4 := ofOptionCheck (by decide)
def edges5 : List (Fin 88 × Fin 88) := [(78,79),(79,78),(80,82),(81,83),(82,80),(83,81),(84,86),(85,87),(86,84),(87,85)]
theorem test5 : checksOption MixedVertex73M0S07.base edges5 := ofOptionCheck (by decide)
end SquareHex.MixedMoves.MixedEdge73M0S07P02
