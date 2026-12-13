import TwinMaterialBook
import TwinMaterialSites00
import TwinMaterialSites04
import TwinMaterialSites08
import TwinMaterialSites12
import TwinMaterialSites16
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Additional
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem good (a : L) : Good a := by
  fin_cases a
  exact good0
  exact good1
  exact good2
  exact good3
  exact good4
  exact good5
  exact good6
  exact good7
  exact good8
  exact good9
  exact good10
  exact good11
  exact good12
  exact good13
  exact good14
  exact good15
  exact good16
  exact good17
  exact good18
theorem closure : P.Check D T mask (code true T) := ⟨fun a=>(good a).1,fun a=>(good a).2.1⟩
theorem sections : SectionCheck P D true T mask := ⟨fun a=>(good a).2.2.1,fun a=>(good a).2.2.2.1⟩
theorem spheres : SphereCheck P D true T := fun a=>(good a).2.2.2.2
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Additional
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Additional.closure
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Additional.sections
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Additional.spheres
