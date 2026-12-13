import FrontierPaletteTable
import Frontier35MaterialChecks
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def read4 : U→Frontier.R35.Material.L := (fun i=>(#[0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,2,1,1,1,1,1,1,3,1,1,1,4,1,1,5,1,1,1,1,1,1,6,6,6,7,6,6,6,6,6,8,6,6,6,9,6,6,10,6,6,6,6,6,6,6,11,11,11,12,11,11,11,11,13,11,11,11,14,11,11,15,11,11,11,11,11,11,11,11])[i.val]!)
def map4 : InternalMap T Frontier.R35.Material.T (slice part mask 4) Frontier.R35.Material.mask := ⟨read4,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem part4 : MaterialLaw T (slice part mask 4) := by
  apply MaterialLaw.pull (g:=map4)
  exact law_of_points Frontier.R35.Material.arithmetic Frontier.R35.Material.closure Frontier.R35.Material.sections Frontier.R35.Material.spheres
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Palette.part4
