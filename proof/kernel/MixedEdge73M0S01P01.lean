import MixedVertex73M0S01
import MixedEdgeCompletions
namespace SquareHex.MixedMoves.MixedEdge73M0S01P01
open EdgeCompletions
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
def edges0 : List (Fin 44 × Fin 44) := [(33,38),(34,37),(35,36),(36,35),(37,34),(38,33)]
theorem test0 : checksOption MixedVertex73M0S01.base edges0 := ofOptionCheck (by decide)
def edges1 : List (Fin 44 × Fin 44) := [(39,39),(40,40),(41,41),(42,42),(43,43)]
theorem test1 : checksOption MixedVertex73M0S01.base edges1 := ofOptionCheck (by decide)
end SquareHex.MixedMoves.MixedEdge73M0S01P01
