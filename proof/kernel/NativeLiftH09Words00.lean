import NativeLiftH09Complete
import NativeReaderWordBinding
import NativeReaderBalance
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H09
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem table4 : ReaderH09.r4w32768.source=hd.source (column 4) := by
  apply table_eq'
  · decide +kernel
  · decide +kernel
theorem literal4 : pulledWord (hd.source (column 4)) (table 0) (targetWord 0) hd.read=32768 :=
  literal_of_candidate hd checked (unique 0) ReaderH09.r4w32768 ReaderH09.r4w32768_ok 4 column (table4) rfl (by decide +kernel)
private theorem table5 : ReaderH09.r5w131072.source=hd.source (column 5) := by
  apply table_eq'
  · decide +kernel
  · decide +kernel
theorem literal5 : pulledWord (hd.source (column 5)) (table 0) (targetWord 0) hd.read=131072 :=
  literal_of_candidate hd checked (unique 0) ReaderH09.r5w131072 ReaderH09.r5w131072_ok 5 column (table5) rfl (by decide +kernel)
private theorem table10 : ReaderH09.r10w32768.source=hd.source (column 10) := by
  apply table_eq'
  · decide +kernel
  · decide +kernel
theorem literal10 : pulledWord (hd.source (column 10)) (table 0) (targetWord 0) hd.read=32768 :=
  literal_of_candidate hd checked (unique 0) ReaderH09.r10w32768 ReaderH09.r10w32768_ok 10 column (table10) rfl (by decide +kernel)
private theorem table11 : ReaderH09.r11w131072.source=hd.source (column 11) := by
  apply table_eq'
  · decide +kernel
  · decide +kernel
theorem literal11 : pulledWord (hd.source (column 11)) (table 0) (targetWord 0) hd.read=131072 :=
  literal_of_candidate hd checked (unique 0) ReaderH09.r11w131072 ReaderH09.r11w131072_ok 11 column (table11) rfl (by decide +kernel)
private theorem table14 : r14w2097184.source=hd.source (column 14) := by
  rfl
theorem literal14 : pulledWord (hd.source (column 14)) (table 1) (targetWord 1) hd.read=2097184 :=
  literal_of_candidate hd checked (unique 1) r14w2097184 r14w2097184_ok 14 column (table14) rfl (by decide +kernel)
private theorem table18 : r18w4194368.source=hd.source (column 18) := by
  rfl
theorem literal18 : pulledWord (hd.source (column 18)) (table 1) (targetWord 1) hd.read=4194368 :=
  literal_of_candidate hd checked (unique 1) r18w4194368 r18w4194368_ok 18 column (table18) rfl (by decide +kernel)
private theorem table19 : r19w131104.source=hd.source (column 19) := by
  rfl
theorem literal19 : pulledWord (hd.source (column 19)) (table 1) (targetWord 1) hd.read=131104 :=
  literal_of_candidate hd checked (unique 1) r19w131104 r19w131104_ok 19 column (table19) rfl (by decide +kernel)
private theorem table20 : r20w262208.source=hd.source (column 20) := by
  rfl
theorem literal20 : pulledWord (hd.source (column 20)) (table 1) (targetWord 1) hd.read=262208 :=
  literal_of_candidate hd checked (unique 1) r20w262208 r20w262208_ok 20 column (table20) rfl (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H09
