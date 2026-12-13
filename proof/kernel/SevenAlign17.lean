import SevenEntry17
import SmallPhysicalCensus
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A17
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def f : Fin 88→Fin 44 := (fun i=>(#[43,42,43,42,41,40,41,40,39,39,38,37,38,37,36,35,36,35,34,33,34,33,32,32,31,30,31,30,29,28,29,28,27,27,26,25,24,23,22,21,20,19,18,17,26,25,24,23,22,21,20,19,18,17,16,16,15,14,15,14,13,12,13,12,11,11,10,9,10,9,8,7,8,7,6,5,6,5,4,4,3,2,3,2,1,0,1,0])[i.val]!)
def reading : Reader H7R2.T (rowTable 2) X17.mask (ownerBit 2) := ⟨f,by decide +kernel,by decide +kernel⟩
theorem align : ProperMaps X17.model.family (E01.sampleFamily (.inl 2)) := by
  rw [show E01.sampleFamily (.inl 2)=nativeFamily 2 0 from (E01.literal_family_eq 2).trans (manuscript_family 2)]
  exact aligned_even reading 0 0 H7R2.packetValid (row_valid 2) [3,2,3,1,2,3,2,3,1,0,3,1,2,3,2,3,1,2,3,0] (by decide +kernel) (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A17
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A17.align
