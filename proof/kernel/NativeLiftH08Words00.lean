import NativeLiftH08Complete
import NativeReaderWordBinding
import NativeReaderBalance
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H08
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem table8 : ReaderH08.r8w8192.source=hd.source (column 8) := by
  apply table_eq'
  · decide +kernel
  · decide +kernel
theorem literal8 : pulledWord (hd.source (column 8)) (table 0) (targetWord 0) hd.read=8192 :=
  literal_of_candidate hd checked (unique 0) ReaderH08.r8w8192 ReaderH08.r8w8192_ok 8 column (table8) rfl (by decide +kernel)
private theorem table9 : ReaderH08.r9w8192.source=hd.source (column 9) := by
  apply table_eq'
  · decide +kernel
  · decide +kernel
theorem literal9 : pulledWord (hd.source (column 9)) (table 0) (targetWord 0) hd.read=8192 :=
  literal_of_candidate hd checked (unique 0) ReaderH08.r9w8192 ReaderH08.r9w8192_ok 9 column (table9) rfl (by decide +kernel)
private theorem table10 : ReaderH08.r10w16384.source=hd.source (column 10) := by
  apply table_eq'
  · decide +kernel
  · decide +kernel
theorem literal10 : pulledWord (hd.source (column 10)) (table 0) (targetWord 0) hd.read=16384 :=
  literal_of_candidate hd checked (unique 0) ReaderH08.r10w16384 ReaderH08.r10w16384_ok 10 column (table10) rfl (by decide +kernel)
private theorem table11 : ReaderH08.r11w16384.source=hd.source (column 11) := by
  apply table_eq'
  · decide +kernel
  · decide +kernel
theorem literal11 : pulledWord (hd.source (column 11)) (table 0) (targetWord 0) hd.read=16384 :=
  literal_of_candidate hd checked (unique 0) ReaderH08.r11w16384 ReaderH08.r11w16384_ok 11 column (table11) rfl (by decide +kernel)
private theorem table14 : r14w1048580.source=hd.source (column 14) := by
  rfl
theorem literal14 : pulledWord (hd.source (column 14)) (table 1) (targetWord 1) hd.read=1048580 :=
  literal_of_candidate hd checked (unique 1) r14w1048580 r14w1048580_ok 14 column (table14) rfl (by decide +kernel)
private theorem table18 : r18w2097156.source=hd.source (column 18) := by
  rfl
theorem literal18 : pulledWord (hd.source (column 18)) (table 1) (targetWord 1) hd.read=2097156 :=
  literal_of_candidate hd checked (unique 1) r18w2097156 r18w2097156_ok 18 column (table18) rfl (by decide +kernel)
private theorem table19 : r19w65540.source=hd.source (column 19) := by
  rfl
theorem literal19 : pulledWord (hd.source (column 19)) (table 1) (targetWord 1) hd.read=65540 :=
  literal_of_candidate hd checked (unique 1) r19w65540 r19w65540_ok 19 column (table19) rfl (by decide +kernel)
private theorem table20 : r20w131076.source=hd.source (column 20) := by
  rfl
theorem literal20 : pulledWord (hd.source (column 20)) (table 1) (targetWord 1) hd.read=131076 :=
  literal_of_candidate hd checked (unique 1) r20w131076 r20w131076_ok 20 column (table20) rfl (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H08
