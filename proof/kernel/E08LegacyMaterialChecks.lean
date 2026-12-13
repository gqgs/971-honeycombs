import E08LegacyMaterialBook
import E08LegacyMaterialSites00
import E08LegacyMaterialSites04
import E08LegacyMaterialSites08
import E08LegacyMaterialSites12
import E08LegacyMaterialSites16
import E08LegacyMaterialSites20
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.LegacyMaterial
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
  exact good19
  exact good20
  exact good21
theorem closure : P.Check D T mask (code true T) := ⟨fun a=>(good a).1,fun a=>(good a).2.1⟩
theorem sections : SectionCheck P D true T mask := ⟨fun a=>(good a).2.2.1,fun a=>(good a).2.2.2.1⟩
theorem spheres : SphereCheck P D true T := fun a=>(good a).2.2.2.2
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.LegacyMaterial
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.LegacyMaterial.closure
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.LegacyMaterial.sections
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.LegacyMaterial.spheres
