import E08Different01
import E08Different02
import E08Different03
import E08Different04
import E08Different05
import E08Different06
import E08Different07
import E08Different08
import E08Different09
import E08Different10
import E08Different11
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def differences : (i : Fin 11)→Difference i.succ :=
  Fin.cases X01.test (Fin.cases X02.test (Fin.cases X03.test (Fin.cases X04.test (Fin.cases X05.test (Fin.cases X06.test (Fin.cases X07.test (Fin.cases X08.test (Fin.cases X09.test (Fin.cases X10.test (Fin.cases X11.test (fun i=>Fin.elim0 i)))))))))))
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.differences
