import SevenEntry12
import SmallPhysicalCensus
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A12
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def f : Fin 88→Fin 44 := (fun i=>(#[0,1,0,1,2,3,2,3,4,4,5,6,5,6,7,8,7,8,9,10,9,10,11,11,12,13,12,13,14,15,14,15,16,16,17,18,19,20,21,22,23,24,25,26,17,18,19,20,21,22,23,24,25,26,27,27,28,29,28,29,30,31,30,31,32,32,33,34,33,34,35,36,35,36,37,38,37,38,39,39,40,41,40,41,42,43,42,43])[i.val]!)
def reading : Reader H7R2.T (rowTable 2) X12.mask (ownerBit 2) := ⟨f,by decide +kernel,by decide +kernel⟩
theorem align : ProperMaps X12.model.family (E01.sampleFamily (.inl 2)) := by
  rw [show E01.sampleFamily (.inl 2)=nativeFamily 2 0 from (E01.literal_family_eq 2).trans (manuscript_family 2)]
  exact aligned_even reading 0 0 H7R2.packetValid (row_valid 2) [] (by decide +kernel) (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A12
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A12.align
