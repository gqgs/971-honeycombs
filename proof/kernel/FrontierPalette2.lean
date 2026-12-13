import FrontierPaletteTable
import TwentyMaterialChecks
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def read2 : U→Twenty.Material.L := (fun i=>(#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,2,1,1,1,1,1,1,3,1,1,1,4,1,1,5,1,6,1,1,1,7,7,7,7,8,7,7,7,7,7,9,7,7,7,10,7,7,11,7,12,7,7,7,7,13,13,13,13,14,13,13,13,13,15,13,13,13,16,13,13,17,13,18,13,13,13,13,13])[i.val]!)
def map2 : InternalMap T Twenty.Material.T (slice part mask 2) Twenty.Material.mask := ⟨read2,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem part2 : MaterialLaw T (slice part mask 2) := by
  apply MaterialLaw.pull (g:=map2)
  exact law_of_points Twenty.Material.arithmetic Twenty.Material.closure Twenty.Material.sections Twenty.Material.spheres
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette.part2
