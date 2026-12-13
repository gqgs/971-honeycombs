import E01JoinedFacetSections
import MaterialE01R04W1024
namespace SquareHex.MixedMoves.FacetE01R04W1024
open Set Census Census.Geometry Marked Marked.NativeWalls Marked.NativeWalls.MaterialCloud
open KleinFans Template Internal E01MaterialDictionary MaterialE01R04W1024 DevelopedE01R04W1024
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
theorem check : SectionCheck pts E01MaterialDictionary.D true T mark := by
  unfold SectionCheck;constructor <;> decide +kernel
theorem section_correct (s : Fin 44) (x : FlagLabel T s ok) (retained : mark x.val.1=false) :
    region mark x∩heldPlane x=(flat '' modeledBody x)∩heldPlane x := by
  apply retained_section (MixedBatch73M0S01.packets 4) pts E01MaterialDictionary.arithmetic _ checked_points check symmetric (supports s) x retained
  decide +kernel
end
end SquareHex.MixedMoves.FacetE01R04W1024
#print axioms SquareHex.MixedMoves.FacetE01R04W1024.check
#print axioms SquareHex.MixedMoves.FacetE01R04W1024.section_correct
