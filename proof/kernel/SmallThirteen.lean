import SmallSeparate00
import SmallSeparate01
import SmallSeparate02
import SmallSeparate03
import SmallSeparate04
import SmallSeparate05
import SmallSeparate06
import SmallSeparate07
import SmallSeparate08
import SmallSeparate09
import SmallSeparate10
import SmallSeparate11
import SmallSeparate12
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem outside (i : Fin 13) (c : Census.Core) : ¬ Census.FullMaps (rep i).family (Census.coreFamily c) := by
  fin_cases i
  exact old0 c
  exact old1 c
  exact old2 c
  exact old3 c
  exact old4 c
  exact old5 c
  exact old6 c
  exact old7 c
  exact old8 c
  exact old9 c
  exact old10 c
  exact old11 c
  exact old12 c
theorem apart (i j : Fin 13) (ne : i≠j) : ¬ Census.FullMaps (rep i).family (rep j).family := by
  fin_cases i
  exact apart0 j ne
  exact apart1 j ne
  exact apart2 j ne
  exact apart3 j ne
  exact apart4 j ne
  exact apart5 j ne
  exact apart6 j ne
  exact apart7 j ne
  exact apart8 j ne
  exact apart9 j ne
  exact apart10 j ne
  exact apart11 j ne
  exact apart12 j ne
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.outside
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.apart
