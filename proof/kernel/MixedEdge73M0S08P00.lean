import MixedVertex73M0S08
import MixedEdgeCompletions
namespace SquareHex.MixedMoves.MixedEdge73M0S08P00
open EdgeCompletions
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
def edges0 : List (Fin 132 × Fin 132) := [(0,0),(1,1),(2,2),(3,3),(4,4)]
theorem test0 : checksOption MixedVertex73M0S08.base edges0 := ofOptionCheck (by decide)
def edges1 : List (Fin 132 × Fin 132) := [(0,121),(1,120),(2,119),(3,118),(4,117),(117,4),(118,3),(119,2),(120,1),(121,0)]
theorem test1 : checksOption MixedVertex73M0S08.base edges1 := ofOptionCheck (by decide)
def edges2 : List (Fin 132 × Fin 132) := [(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14)]
theorem test2 : checksOption MixedVertex73M0S08.base edges2 := ofOptionCheck (by decide)
def edges3 : List (Fin 132 × Fin 132) := [(5,7),(6,8),(7,5),(8,6),(9,11),(10,12),(11,9),(12,10),(13,14),(14,13)]
theorem test3 : checksOption MixedVertex73M0S08.base edges3 := ofOptionCheck (by decide)
def edges4 : List (Fin 132 × Fin 132) := [(5,129),(6,128),(7,131),(8,130),(9,125),(10,124),(11,127),(12,126),(13,122),(14,123),(122,13),(123,14),(124,10),(125,9),(126,12),(127,11),(128,6),(129,5),(130,8),(131,7)]
theorem test4 : checksOption MixedVertex73M0S08.base edges4 := ofOptionCheck (by decide)
def edges5 : List (Fin 132 × Fin 132) := [(5,131),(6,130),(7,129),(8,128),(9,127),(10,126),(11,125),(12,124),(13,123),(14,122),(122,14),(123,13),(124,12),(125,11),(126,10),(127,9),(128,8),(129,7),(130,6),(131,5)]
theorem test5 : checksOption MixedVertex73M0S08.base edges5 := ofOptionCheck (by decide)
def edges6 : List (Fin 132 × Fin 132) := [(15,15),(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26)]
theorem test6 : checksOption MixedVertex73M0S08.base edges6 := ofOptionCheck (by decide)
def edges7 : List (Fin 132 × Fin 132) := [(15,17),(16,18),(17,15),(18,16),(19,21),(20,22),(21,19),(22,20),(23,25),(24,26),(25,23),(26,24)]
theorem test7 : checksOption MixedVertex73M0S08.base edges7 := ofOptionCheck (by decide)
def edges8 : List (Fin 132 × Fin 132) := [(15,24),(16,23),(17,26),(18,25),(19,20),(20,19),(21,22),(22,21),(23,16),(24,15),(25,18),(26,17)]
theorem test8 : checksOption MixedVertex73M0S08.base edges8 := ofOptionCheck (by decide)
def edges9 : List (Fin 132 × Fin 132) := [(15,26),(16,25),(17,24),(18,23),(19,22),(20,21),(21,20),(22,19),(23,18),(24,17),(25,16),(26,15)]
theorem test9 : checksOption MixedVertex73M0S08.base edges9 := ofOptionCheck (by decide)
def edges10 : List (Fin 132 × Fin 132) := [(15,99),(16,100),(17,101),(18,102),(19,103),(20,104),(21,105),(22,106),(23,107),(24,108),(25,109),(26,110),(99,15),(100,16),(101,17),(102,18),(103,19),(104,20),(105,21),(106,22),(107,23),(108,24),(109,25),(110,26)]
theorem test10 : checksOption MixedVertex73M0S08.base edges10 := ofOptionCheck (by decide)
def edges11 : List (Fin 132 × Fin 132) := [(15,101),(16,102),(17,99),(18,100),(19,105),(20,106),(21,103),(22,104),(23,109),(24,110),(25,107),(26,108),(99,17),(100,18),(101,15),(102,16),(103,21),(104,22),(105,19),(106,20),(107,25),(108,26),(109,23),(110,24)]
theorem test11 : checksOption MixedVertex73M0S08.base edges11 := ofOptionCheck (by decide)
end SquareHex.MixedMoves.MixedEdge73M0S08P00
