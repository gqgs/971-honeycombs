import MixedVertex73M0S02
import MixedEdgeCompletions
namespace SquareHex.MixedMoves.MixedEdge73M0S02P00
open EdgeCompletions
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
def edges0 : List (Fin 44 × Fin 44) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9)]
theorem test0 : checksOption MixedVertex73M0S02.base edges0 := ofOptionCheck (by decide)
def edges1 : List (Fin 44 × Fin 44) := [(0,2),(1,3),(2,0),(3,1),(4,6),(5,7),(6,4),(7,5),(8,9),(9,8)]
theorem test1 : checksOption MixedVertex73M0S02.base edges1 := ofOptionCheck (by decide)
def edges2 : List (Fin 44 × Fin 44) := [(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,20),(21,21)]
theorem test2 : checksOption MixedVertex73M0S02.base edges2 := ofOptionCheck (by decide)
def edges3 : List (Fin 44 × Fin 44) := [(10,12),(11,13),(12,10),(13,11),(14,16),(15,17),(16,14),(17,15),(18,20),(19,21),(20,18),(21,19)]
theorem test3 : checksOption MixedVertex73M0S02.base edges3 := ofOptionCheck (by decide)
def edges4 : List (Fin 44 × Fin 44) := [(10,19),(11,18),(12,21),(13,20),(14,15),(15,14),(16,17),(17,16),(18,11),(19,10),(20,13),(21,12)]
theorem test4 : checksOption MixedVertex73M0S02.base edges4 := ofOptionCheck (by decide)
def edges5 : List (Fin 44 × Fin 44) := [(10,21),(11,20),(12,19),(13,18),(14,17),(15,16),(16,15),(17,14),(18,13),(19,12),(20,11),(21,10)]
theorem test5 : checksOption MixedVertex73M0S02.base edges5 := ofOptionCheck (by decide)
def edges6 : List (Fin 44 × Fin 44) := [(22,22),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,31),(32,32),(33,33)]
theorem test6 : checksOption MixedVertex73M0S02.base edges6 := ofOptionCheck (by decide)
def edges7 : List (Fin 44 × Fin 44) := [(22,23),(23,22),(24,26),(25,27),(26,24),(27,25),(28,30),(29,31),(30,28),(31,29),(32,33),(33,32)]
theorem test7 : checksOption MixedVertex73M0S02.base edges7 := ofOptionCheck (by decide)
def edges8 : List (Fin 44 × Fin 44) := [(34,34),(35,35),(36,36),(37,37),(38,38)]
theorem test8 : checksOption MixedVertex73M0S02.base edges8 := ofOptionCheck (by decide)
def edges9 : List (Fin 44 × Fin 44) := [(34,39),(35,40),(36,41),(37,42),(38,43),(39,34),(40,35),(41,36),(42,37),(43,38)]
theorem test9 : checksOption MixedVertex73M0S02.base edges9 := ofOptionCheck (by decide)
def edges10 : List (Fin 44 × Fin 44) := [(39,39),(40,40),(41,41),(42,42),(43,43)]
theorem test10 : checksOption MixedVertex73M0S02.base edges10 := ofOptionCheck (by decide)
end SquareHex.MixedMoves.MixedEdge73M0S02P00
