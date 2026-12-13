import NativeLiftH10Complete
import NativeReaderWordBinding
import NativeReaderBalance
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H10
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem table8 : ReaderH10.r8w32768.source=hd.source (column 8) := by
  apply table_eq'
  · decide +kernel
  · decide +kernel
theorem literal8 : pulledWord (hd.source (column 8)) (table 0) (targetWord 0) hd.read=32768 :=
  literal_of_candidate hd checked (unique 0) ReaderH10.r8w32768 ReaderH10.r8w32768_ok 8 column (table8) rfl (by decide +kernel)
private theorem table9 : ReaderH10.r9w32768.source=hd.source (column 9) := by
  apply table_eq'
  · decide +kernel
  · decide +kernel
theorem literal9 : pulledWord (hd.source (column 9)) (table 0) (targetWord 0) hd.read=32768 :=
  literal_of_candidate hd checked (unique 0) ReaderH10.r9w32768 ReaderH10.r9w32768_ok 9 column (table9) rfl (by decide +kernel)
private theorem table10 : r10w131072.source=hd.source (column 10) := by
  rfl
theorem literal10 : pulledWord (hd.source (column 10)) (table 0) (targetWord 0) hd.read=131072 :=
  literal_of_candidate hd checked (unique 0) r10w131072 r10w131072_ok 10 column (table10) rfl (by decide +kernel)
private theorem table11 : r11w131072.source=hd.source (column 11) := by
  rfl
theorem literal11 : pulledWord (hd.source (column 11)) (table 0) (targetWord 0) hd.read=131072 :=
  literal_of_candidate hd checked (unique 0) r11w131072 r11w131072_ok 11 column (table11) rfl (by decide +kernel)
private theorem table14 : ReaderH10.r14w2097184.source=hd.source (column 14) := by
  apply table_eq'
  · decide +kernel
  · decide +kernel
theorem literal14 : pulledWord (hd.source (column 14)) (table 1) (targetWord 1) hd.read=2097184 :=
  literal_of_candidate hd checked (unique 1) ReaderH10.r14w2097184 ReaderH10.r14w2097184_ok 14 column (table14) rfl (by decide +kernel)
private theorem table18 : ReaderH10.r18w4194368.source=hd.source (column 18) := by
  apply table_eq'
  · decide +kernel
  · decide +kernel
theorem literal18 : pulledWord (hd.source (column 18)) (table 1) (targetWord 1) hd.read=4194368 :=
  literal_of_candidate hd checked (unique 1) ReaderH10.r18w4194368 ReaderH10.r18w4194368_ok 18 column (table18) rfl (by decide +kernel)
private theorem table19 : r19w131104.source=hd.source (column 19) := by
  rfl
theorem literal19 : pulledWord (hd.source (column 19)) (table 1) (targetWord 1) hd.read=131104 :=
  literal_of_candidate hd checked (unique 1) r19w131104 r19w131104_ok 19 column (table19) rfl (by decide +kernel)
private theorem table20 : r20w262208.source=hd.source (column 20) := by
  rfl
theorem literal20 : pulledWord (hd.source (column 20)) (table 1) (targetWord 1) hd.read=262208 :=
  literal_of_candidate hd checked (unique 1) r20w262208 r20w262208_ok 20 column (table20) rfl (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H10
