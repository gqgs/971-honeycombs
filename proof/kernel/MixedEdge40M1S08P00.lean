import MixedVertex40M1S08
import MixedEdgeCompletions
namespace SquareHex.MixedMoves.MixedEdge40M1S08P00
open EdgeCompletions
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
def edges0 : List (Fin 30 × Fin 30) := [(0,0),(1,1),(2,2),(3,3),(4,4)]
theorem test0 : checksOption MixedVertex40M1S08.base edges0 := ofOptionCheck (by decide)
def edges1 : List (Fin 30 × Fin 30) := [(0,5),(1,6),(2,7),(3,8),(4,9),(5,0),(6,1),(7,2),(8,3),(9,4)]
theorem test1 : checksOption MixedVertex40M1S08.base edges1 := ofOptionCheck (by decide)
def edges2 : List (Fin 30 × Fin 30) := [(5,5),(6,6),(7,7),(8,8),(9,9)]
theorem test2 : checksOption MixedVertex40M1S08.base edges2 := ofOptionCheck (by decide)
def edges3 : List (Fin 30 × Fin 30) := [(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19)]
theorem test3 : checksOption MixedVertex40M1S08.base edges3 := ofOptionCheck (by decide)
def edges4 : List (Fin 30 × Fin 30) := [(10,12),(11,13),(12,10),(13,11),(14,16),(15,17),(16,14),(17,15),(18,19),(19,18)]
theorem test4 : checksOption MixedVertex40M1S08.base edges4 := ofOptionCheck (by decide)
def edges5 : List (Fin 30 × Fin 30) := [(10,23),(11,22),(12,26),(13,27),(14,29),(15,28),(16,20),(17,21),(18,25),(19,24),(20,16),(21,17),(22,11),(23,10),(24,19),(25,18),(26,12),(27,13),(28,15),(29,14)]
theorem test5 : checksOption MixedVertex40M1S08.base edges5 := ofOptionCheck (by decide)
def edges6 : List (Fin 30 × Fin 30) := [(10,26),(11,27),(12,23),(13,22),(14,20),(15,21),(16,29),(17,28),(18,24),(19,25),(20,14),(21,15),(22,13),(23,12),(24,18),(25,19),(26,10),(27,11),(28,17),(29,16)]
theorem test6 : checksOption MixedVertex40M1S08.base edges6 := ofOptionCheck (by decide)
def edges7 : List (Fin 30 × Fin 30) := [(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29)]
theorem test7 : checksOption MixedVertex40M1S08.base edges7 := ofOptionCheck (by decide)
def edges8 : List (Fin 30 × Fin 30) := [(20,29),(21,28),(22,27),(23,26),(24,25),(25,24),(26,23),(27,22),(28,21),(29,20)]
theorem test8 : checksOption MixedVertex40M1S08.base edges8 := ofOptionCheck (by decide)
end SquareHex.MixedMoves.MixedEdge40M1S08P00
