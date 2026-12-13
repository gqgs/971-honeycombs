import NativeLiftH10Complete
import NativeReaderWordBinding
import NativeReaderBalance
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H10
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem table64 : r64w32.source=hd.source (column 64) := by
  rfl
theorem literal64 : pulledWord (hd.source (column 64)) (table 1) (targetWord 1) hd.read=32 :=
  literal_of_candidate hd checked (unique 1) r64w32 r64w32_ok 64 column (table64) rfl (by decide +kernel)
private theorem table67 : r67w64.source=hd.source (column 67) := by
  rfl
theorem literal67 : pulledWord (hd.source (column 67)) (table 1) (targetWord 1) hd.read=64 :=
  literal_of_candidate hd checked (unique 1) r67w64 r67w64_ok 67 column (table67) rfl (by decide +kernel)
private theorem table68 : r68w32.source=hd.source (column 68) := by
  rfl
theorem literal68 : pulledWord (hd.source (column 68)) (table 1) (targetWord 1) hd.read=32 :=
  literal_of_candidate hd checked (unique 1) r68w32 r68w32_ok 68 column (table68) rfl (by decide +kernel)
private theorem table69 : r69w64.source=hd.source (column 69) := by
  rfl
theorem literal69 : pulledWord (hd.source (column 69)) (table 1) (targetWord 1) hd.read=64 :=
  literal_of_candidate hd checked (unique 1) r69w64 r69w64_ok 69 column (table69) rfl (by decide +kernel)
private theorem table78 : r78w32768.source=hd.source (column 78) := by
  rfl
theorem literal78 : pulledWord (hd.source (column 78)) (table 0) (targetWord 0) hd.read=32768 :=
  literal_of_candidate hd checked (unique 0) r78w32768 r78w32768_ok 78 column (table78) rfl (by decide +kernel)
private theorem table79 : r79w32768.source=hd.source (column 79) := by
  rfl
theorem literal79 : pulledWord (hd.source (column 79)) (table 0) (targetWord 0) hd.read=32768 :=
  literal_of_candidate hd checked (unique 0) r79w32768 r79w32768_ok 79 column (table79) rfl (by decide +kernel)
private theorem table80 : r80w32768.source=hd.source (column 80) := by
  rfl
theorem literal80 : pulledWord (hd.source (column 80)) (table 0) (targetWord 0) hd.read=32768 :=
  literal_of_candidate hd checked (unique 0) r80w32768 r80w32768_ok 80 column (table80) rfl (by decide +kernel)
private theorem table81 : r81w32768.source=hd.source (column 81) := by
  rfl
theorem literal81 : pulledWord (hd.source (column 81)) (table 0) (targetWord 0) hd.read=32768 :=
  literal_of_candidate hd checked (unique 0) r81w32768 r81w32768_ok 81 column (table81) rfl (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H10
