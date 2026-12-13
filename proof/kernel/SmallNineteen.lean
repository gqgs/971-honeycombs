import SmallThirteen
import SmallOriginalBindings
import SmallPair0
import SmallPair1
import SmallPair2
import SmallPair3
import SmallPair4
import SmallPair5
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def label : Fin 19→Fin 13 := ![0,0,1,1,2,2,3,3,4,4,5,5,6,7,8,9,10,11,12]
def witnessIndex : Fin 13→Fin 19 := ![0,2,4,6,8,10,12,13,14,15,16,17,18]
theorem label_onto : Function.Surjective label := fun k=>⟨witnessIndex k,(by decide +kernel : ∀ k,label (witnessIndex k)=k) k⟩
theorem align (i : Fin 19) : ProperMaps (entry19 i).family (rep (label i)).family := by
  fin_cases i
  exact ProperMaps.refl _
  exact Pair0.proper
  exact ProperMaps.refl _
  exact Pair1.proper
  exact ProperMaps.refl _
  exact Pair2.proper
  exact ProperMaps.refl _
  exact Pair3.proper
  exact ProperMaps.refl _
  exact Pair4.proper
  exact ProperMaps.refl _
  exact Pair5.proper
  exact ProperMaps.refl _
  exact ProperMaps.refl _
  exact ProperMaps.refl _
  exact ProperMaps.refl _
  exact ProperMaps.refl _
  exact ProperMaps.refl _
  exact ProperMaps.refl _
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.label_onto
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.align
