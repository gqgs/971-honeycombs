import MixedVertex73M0S04
import MixedEdgeCompletions
namespace SquareHex.MixedMoves.MixedEdge73M0S04P00
open EdgeCompletions
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
def edges0 : List (Fin 66 × Fin 66) := [(0,0),(1,1),(2,2),(3,3),(4,4)]
theorem test0 : checksOption MixedVertex73M0S04.base edges0 := ofOptionCheck (by decide)
def edges1 : List (Fin 66 × Fin 66) := [(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14)]
theorem test1 : checksOption MixedVertex73M0S04.base edges1 := ofOptionCheck (by decide)
def edges2 : List (Fin 66 × Fin 66) := [(5,7),(6,8),(7,5),(8,6),(9,11),(10,12),(11,9),(12,10),(13,14),(14,13)]
theorem test2 : checksOption MixedVertex73M0S04.base edges2 := ofOptionCheck (by decide)
def edges3 : List (Fin 66 × Fin 66) := [(15,15),(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26)]
theorem test3 : checksOption MixedVertex73M0S04.base edges3 := ofOptionCheck (by decide)
def edges4 : List (Fin 66 × Fin 66) := [(15,17),(16,18),(17,15),(18,16),(19,21),(20,22),(21,19),(22,20),(23,25),(24,26),(25,23),(26,24)]
theorem test4 : checksOption MixedVertex73M0S04.base edges4 := ofOptionCheck (by decide)
def edges5 : List (Fin 66 × Fin 66) := [(15,24),(16,23),(17,26),(18,25),(19,20),(20,19),(21,22),(22,21),(23,16),(24,15),(25,18),(26,17)]
theorem test5 : checksOption MixedVertex73M0S04.base edges5 := ofOptionCheck (by decide)
def edges6 : List (Fin 66 × Fin 66) := [(15,26),(16,25),(17,24),(18,23),(19,22),(20,21),(21,20),(22,19),(23,18),(24,17),(25,16),(26,15)]
theorem test6 : checksOption MixedVertex73M0S04.base edges6 := ofOptionCheck (by decide)
def edges7 : List (Fin 66 × Fin 66) := [(27,27),(28,28),(29,29),(30,30),(31,31),(32,32)]
theorem test7 : checksOption MixedVertex73M0S04.base edges7 := ofOptionCheck (by decide)
def edges8 : List (Fin 66 × Fin 66) := [(27,32),(28,31),(29,30),(30,29),(31,28),(32,27)]
theorem test8 : checksOption MixedVertex73M0S04.base edges8 := ofOptionCheck (by decide)
def edges9 : List (Fin 66 × Fin 66) := [(33,33),(34,34),(35,35),(36,36),(37,37),(38,38)]
theorem test9 : checksOption MixedVertex73M0S04.base edges9 := ofOptionCheck (by decide)
def edges10 : List (Fin 66 × Fin 66) := [(39,39),(40,40),(41,41),(42,42),(43,43),(44,44),(45,45),(46,46),(47,47),(48,48),(49,49),(50,50)]
theorem test10 : checksOption MixedVertex73M0S04.base edges10 := ofOptionCheck (by decide)
def edges11 : List (Fin 66 × Fin 66) := [(39,40),(40,39),(41,43),(42,44),(43,41),(44,42),(45,47),(46,48),(47,45),(48,46),(49,50),(50,49)]
theorem test11 : checksOption MixedVertex73M0S04.base edges11 := ofOptionCheck (by decide)
end SquareHex.MixedMoves.MixedEdge73M0S04P00
