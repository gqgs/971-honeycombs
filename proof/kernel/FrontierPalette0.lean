import FrontierPaletteTable
import SevenMaterialChecks
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def read0 : U→Seven.Material.L := (fun i=>(#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,13,14,13,13,13,15,16,13,17,13,13,13,18,13,13,13,13,13,13,13,13,13,13,19,19,20,19,19,19,21,19,22,19,19,19,23,19,19,19,19,19,19,19,19,19,19,24,25,25,26,25,25,25,25,27,25,25,25,28,25,25,25,25,25,25,25,25,25,25,29,30])[i.val]!)
def map0 : InternalMap T Seven.Material.T (slice part mask 0) Seven.Material.mask := ⟨read0,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem part0 : MaterialLaw T (slice part mask 0) := by
  apply MaterialLaw.pull (g:=map0)
  exact law_of_points Seven.Material.arithmetic Seven.Material.closure Seven.Material.sections Seven.Material.spheres
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette.part0
