import FrontierPalette0
import FrontierPalette1
import FrontierPalette2
import FrontierPalette3
import FrontierPalette4
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem law : MaterialLaw T mask := by
  apply law_of_partition T mask part closed
  intro j;fin_cases j
  exact part0
  exact part1
  exact part2
  exact part3
  exact part4
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette.law
