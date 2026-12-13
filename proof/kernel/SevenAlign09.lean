import SevenEntry09
import SmallPhysicalCensus
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A09
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def f : Fin 88→Fin 22 := (fun i=>(#[0,1,0,1,2,3,2,3,4,4,5,6,5,6,7,8,7,8,9,10,9,10,11,11,12,13,12,13,14,15,14,15,16,16,17,18,19,20,21,21,20,19,18,17,17,18,19,20,21,21,20,19,18,17,16,16,15,14,15,14,13,12,13,12,11,11,10,9,10,9,8,7,8,7,6,5,6,5,4,4,3,2,3,2,1,0,1,0])[i.val]!)
def reading : Reader H7R2.T E01.ZeroReaderRows.H00R000.T X09.mask (fun _=>false) := ⟨f,by decide +kernel,by decide +kernel⟩
theorem align : ProperMaps X09.model.family (E01.sampleFamily (.inl 0)) := by
  rw [show E01.sampleFamily (.inl 0)=bodyFamily (E01.bodiesAt 0) from rfl,←E01.ZeroReaderRows.H00R000.physical_family]
  exact aligned_even reading 0 0 H7R2.packetValid E01.ZeroReaderRows.H00R000.valid [] (by decide +kernel) (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A09
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A09.align
