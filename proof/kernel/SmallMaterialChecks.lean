import SmallMaterialBook
import SmallMaterialSites00
import SmallMaterialSites04
import SmallMaterialSites08
import SmallMaterialSites12
import SmallMaterialSites16
import SmallMaterialSites20
import SmallMaterialSites24
import SmallMaterialSites28
import SmallMaterialSites32
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Material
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
  exact good22
  exact good23
  exact good24
  exact good25
  exact good26
  exact good27
  exact good28
  exact good29
  exact good30
  exact good31
  exact good32
  exact good33
theorem closure : P.Check D T mask (code true T) := ⟨fun a=>(good a).1,fun a=>(good a).2.1⟩
theorem sections : SectionCheck P D true T mask := ⟨fun a=>(good a).2.2.1,fun a=>(good a).2.2.2.1⟩
theorem spheres : SphereCheck P D true T := fun a=>(good a).2.2.2.2
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Material
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Material.closure
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Material.sections
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Material.spheres
