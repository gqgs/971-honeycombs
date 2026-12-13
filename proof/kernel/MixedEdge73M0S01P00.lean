import MixedVertex73M0S01
import MixedEdgeCompletions
namespace SquareHex.MixedMoves.MixedEdge73M0S01P00
open EdgeCompletions
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
def edges0 : List (Fin 44 × Fin 44) := [(0,0),(1,1),(2,2),(3,3),(4,4)]
theorem test0 : checksOption MixedVertex73M0S01.base edges0 := ofOptionCheck (by decide)
def edges1 : List (Fin 44 × Fin 44) := [(0,43),(1,42),(2,41),(3,40),(4,39),(39,4),(40,3),(41,2),(42,1),(43,0)]
theorem test1 : checksOption MixedVertex73M0S01.base edges1 := ofOptionCheck (by decide)
def edges2 : List (Fin 44 × Fin 44) := [(5,5),(6,6),(7,7),(8,8),(9,9),(10,10)]
theorem test2 : checksOption MixedVertex73M0S01.base edges2 := ofOptionCheck (by decide)
def edges3 : List (Fin 44 × Fin 44) := [(5,10),(6,9),(7,8),(8,7),(9,6),(10,5)]
theorem test3 : checksOption MixedVertex73M0S01.base edges3 := ofOptionCheck (by decide)
def edges4 : List (Fin 44 × Fin 44) := [(5,33),(6,34),(7,35),(8,36),(9,37),(10,38),(33,5),(34,6),(35,7),(36,8),(37,9),(38,10)]
theorem test4 : checksOption MixedVertex73M0S01.base edges4 := ofOptionCheck (by decide)
def edges5 : List (Fin 44 × Fin 44) := [(5,38),(6,37),(7,36),(8,35),(9,34),(10,33),(33,10),(34,9),(35,8),(36,7),(37,6),(38,5)]
theorem test5 : checksOption MixedVertex73M0S01.base edges5 := ofOptionCheck (by decide)
def edges6 : List (Fin 44 × Fin 44) := [(11,11),(12,12),(13,13),(14,14),(15,15),(16,16)]
theorem test6 : checksOption MixedVertex73M0S01.base edges6 := ofOptionCheck (by decide)
def edges7 : List (Fin 44 × Fin 44) := [(11,32),(12,31),(13,30),(14,29),(15,28),(16,27),(27,16),(28,15),(29,14),(30,13),(31,12),(32,11)]
theorem test7 : checksOption MixedVertex73M0S01.base edges7 := ofOptionCheck (by decide)
def edges8 : List (Fin 44 × Fin 44) := [(17,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26)]
theorem test8 : checksOption MixedVertex73M0S01.base edges8 := ofOptionCheck (by decide)
def edges9 : List (Fin 44 × Fin 44) := [(17,26),(18,25),(19,24),(20,23),(21,22),(22,21),(23,20),(24,19),(25,18),(26,17)]
theorem test9 : checksOption MixedVertex73M0S01.base edges9 := ofOptionCheck (by decide)
def edges10 : List (Fin 44 × Fin 44) := [(27,27),(28,28),(29,29),(30,30),(31,31),(32,32)]
theorem test10 : checksOption MixedVertex73M0S01.base edges10 := ofOptionCheck (by decide)
def edges11 : List (Fin 44 × Fin 44) := [(33,33),(34,34),(35,35),(36,36),(37,37),(38,38)]
theorem test11 : checksOption MixedVertex73M0S01.base edges11 := ofOptionCheck (by decide)
end SquareHex.MixedMoves.MixedEdge73M0S01P00
