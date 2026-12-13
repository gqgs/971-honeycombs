import FrontierPaletteTable
import SmallMaterialChecks
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def read1 : U→Small.Material.L := (fun i=>(#[0,0,0,0,0,0,0,0,0,0,0,0,0,16,17,16,16,16,16,16,16,19,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,22,23,22,22,22,22,22,25,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,28,29,28,28,28,28,31,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28])[i.val]!)
def map1 : InternalMap T Small.Material.T (slice part mask 1) Small.Material.mask := ⟨read1,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem part1 : MaterialLaw T (slice part mask 1) := by
  apply MaterialLaw.pull (g:=map1)
  exact law_of_points Small.Material.arithmetic Small.Material.closure Small.Material.sections Small.Material.spheres
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette.part1
