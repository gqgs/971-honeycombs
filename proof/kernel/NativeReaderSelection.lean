import NativeReaderH05Block00
import NativeReaderH06Block00
import NativeReaderH08Block00
import NativeReaderH09Block00
import NativeReaderH10Block00
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
abbrev Extra := Fin 16
def entry : Extra→Entry := ![ReaderH05.r1w32768_entry,ReaderH05.r2w32_entry,ReaderH06.r1w32768_entry,ReaderH06.r2w32_entry,ReaderH08.r8w8192_entry,ReaderH08.r9w8192_entry,ReaderH08.r10w16384_entry,ReaderH08.r11w16384_entry,ReaderH09.r4w32768_entry,ReaderH09.r5w131072_entry,ReaderH09.r10w32768_entry,ReaderH09.r11w131072_entry,ReaderH10.r8w32768_entry,ReaderH10.r9w32768_entry,ReaderH10.r14w2097184_entry,ReaderH10.r18w4194368_entry]
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer
