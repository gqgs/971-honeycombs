import SmallEntry00
import SmallEntry01
import SmallEntry02
import SmallEntry03
import SmallEntry04
import SmallEntry05
import SmallEntry06
import SmallEntry07
import SmallEntry08
import SmallEntry09
import SmallEntry10
import SmallEntry11
import SmallEntry12
import SmallEntry13
import SmallEntry14
import SmallEntry15
import SmallEntry16
import SmallEntry17
import SmallEntry18
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
structure ArchiveSetting where
  size : Nat
  root : Fin size
  T : Table (Fin size)
  valid : Valid true T
  header : Nat
  row : Nat
  word : Nat
def ArchiveSetting.family (s : ArchiveSetting) := groupFamily s.T s.root s.valid (ConvexRegions.EndpointMarks.erased s.T s.word)
def entry19 : Fin 19→Model := ![X00.model,X01.model,X02.model,X03.model,X04.model,X05.model,X06.model,X07.model,X08.model,X09.model,X10.model,X11.model,X12.model,X13.model,X14.model,X15.model,X16.model,X17.model,X18.model]
def original : Fin 19→ArchiveSetting := ![⟨_,0,MixedBatch73M0S02Cols.rows 1,(MixedBatch73M0S02Cols.firstRanks 1).1,2,1,16⟩,⟨_,0,MixedBatch73M0S02Cols.rows 1,(MixedBatch73M0S02Cols.firstRanks 1).1,2,1,32⟩,⟨_,0,MixedBatch73M0S02Cols.rows 4,(MixedBatch73M0S02Cols.firstRanks 4).1,2,4,8⟩,⟨_,0,MixedBatch73M0S02Cols.rows 4,(MixedBatch73M0S02Cols.firstRanks 4).1,2,4,16⟩,⟨_,0,MixedBatch73M0S02Cols.rows 5,(MixedBatch73M0S02Cols.firstRanks 5).1,2,5,8⟩,⟨_,0,MixedBatch73M0S02Cols.rows 5,(MixedBatch73M0S02Cols.firstRanks 5).1,2,5,16⟩,⟨_,0,MixedBatch73M0S03Cols.rows 1,(MixedBatch73M0S03Cols.firstRanks 1).1,3,1,16⟩,⟨_,0,MixedBatch73M0S03Cols.rows 1,(MixedBatch73M0S03Cols.firstRanks 1).1,3,1,32⟩,⟨_,0,MixedBatch73M0S03Cols.rows 4,(MixedBatch73M0S03Cols.firstRanks 4).1,3,4,8⟩,⟨_,0,MixedBatch73M0S03Cols.rows 4,(MixedBatch73M0S03Cols.firstRanks 4).1,3,4,16⟩,⟨_,0,MixedBatch73M0S03Cols.rows 5,(MixedBatch73M0S03Cols.firstRanks 5).1,3,5,8⟩,⟨_,0,MixedBatch73M0S03Cols.rows 5,(MixedBatch73M0S03Cols.firstRanks 5).1,3,5,16⟩,⟨_,0,MixedBatch73M0S04Cols.rows 1,(MixedBatch73M0S04Cols.firstRanks 1).1,4,1,128⟩,⟨_,0,MixedBatch73M0S04Cols.rows 1,(MixedBatch73M0S04Cols.firstRanks 1).1,4,1,256⟩,⟨_,0,MixedBatch73M0S04Cols.rows 1,(MixedBatch73M0S04Cols.firstRanks 1).1,4,1,8320⟩,⟨_,0,MixedBatch73M0S04Cols.rows 1,(MixedBatch73M0S04Cols.firstRanks 1).1,4,1,8448⟩,⟨_,0,MixedBatch73M0S04Cols.rows 1,(MixedBatch73M0S04Cols.firstRanks 1).1,4,1,32768⟩,⟨_,0,MixedBatch73M0S04Cols.rows 1,(MixedBatch73M0S04Cols.firstRanks 1).1,4,1,32896⟩,⟨_,0,MixedBatch73M0S04Cols.rows 1,(MixedBatch73M0S04Cols.firstRanks 1).1,4,1,33024⟩]
def identifier (i : Fin 19) := ((original i).header,(original i).row,(original i).word)
theorem identifiers_unique : Function.Injective identifier := by intro i j;exact (by decide +kernel : ∀ i j,identifier i=identifier j → i=j) i j
theorem original_binding (i : Fin 19) : (entry19 i).family=(original i).family := by
  fin_cases i
  exact X00.archive_family
  exact X01.archive_family
  exact X02.archive_family
  exact X03.archive_family
  exact X04.archive_family
  exact X05.archive_family
  exact X06.archive_family
  exact X07.archive_family
  exact X08.archive_family
  exact X09.archive_family
  exact X10.archive_family
  exact X11.archive_family
  exact X12.archive_family
  exact X13.archive_family
  exact X14.archive_family
  exact X15.archive_family
  exact X16.archive_family
  exact X17.archive_family
  exact X18.archive_family
theorem original_physical (i : Fin 19) : ∃ (I : Type) (B : I→Set Triple),PhysicalTiling (length true) B ∧ (original i).family=bodyFamily B := by
  rw [←original_binding];exact ⟨_,_,(entry19 i).geometry.physical,literal_family.symm⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.identifiers_unique
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.original_binding
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.original_physical
