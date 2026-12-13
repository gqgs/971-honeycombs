import FrontierPaletteTable
import Frontier22MaterialChecks
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def read3 : U→Frontier.R22.Material.L := (fun i=>(#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,1,1,1,1,1,1,3,1,1,1,4,1,1,5,1,6,7,8,9,9,9,9,9,10,9,9,9,9,9,11,9,9,9,12,9,9,13,9,14,15,16,9,17,17,17,17,17,18,17,17,17,17,19,17,17,17,20,17,17,21,17,22,23,24,17,17])[i.val]!)
def map3 : InternalMap T Frontier.R22.Material.T (slice part mask 3) Frontier.R22.Material.mask := ⟨read3,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem part3 : MaterialLaw T (slice part mask 3) := by
  apply MaterialLaw.pull (g:=map3)
  exact law_of_points Frontier.R22.Material.arithmetic Frontier.R22.Material.closure Frontier.R22.Material.sections Frontier.R22.Material.spheres
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette.part3
