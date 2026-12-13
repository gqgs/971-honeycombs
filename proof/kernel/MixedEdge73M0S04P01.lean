import MixedVertex73M0S04
import MixedEdgeCompletions
namespace SquareHex.MixedMoves.MixedEdge73M0S04P01
open EdgeCompletions
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
def edges0 : List (Fin 66 × Fin 66) := [(51,51),(52,52),(53,53),(54,54),(55,55)]
theorem test0 : checksOption MixedVertex73M0S04.base edges0 := ofOptionCheck (by decide)
def edges1 : List (Fin 66 × Fin 66) := [(51,56),(52,57),(53,58),(54,59),(55,60),(56,51),(57,52),(58,53),(59,54),(60,55)]
theorem test1 : checksOption MixedVertex73M0S04.base edges1 := ofOptionCheck (by decide)
def edges2 : List (Fin 66 × Fin 66) := [(51,61),(52,62),(53,63),(54,64),(55,65),(61,51),(62,52),(63,53),(64,54),(65,55)]
theorem test2 : checksOption MixedVertex73M0S04.base edges2 := ofOptionCheck (by decide)
def edges3 : List (Fin 66 × Fin 66) := [(56,56),(57,57),(58,58),(59,59),(60,60)]
theorem test3 : checksOption MixedVertex73M0S04.base edges3 := ofOptionCheck (by decide)
def edges4 : List (Fin 66 × Fin 66) := [(56,61),(57,62),(58,63),(59,64),(60,65),(61,56),(62,57),(63,58),(64,59),(65,60)]
theorem test4 : checksOption MixedVertex73M0S04.base edges4 := ofOptionCheck (by decide)
def edges5 : List (Fin 66 × Fin 66) := [(61,61),(62,62),(63,63),(64,64),(65,65)]
theorem test5 : checksOption MixedVertex73M0S04.base edges5 := ofOptionCheck (by decide)
end SquareHex.MixedMoves.MixedEdge73M0S04P01
