import NativeFurtherSelection
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem same_source_11 : FurtherH11R00.r11w8388608.source=FurtherH11R05.r11w33554432.source ∧ FurtherH11R05.r11w33554432.source=FurtherH11R07.r11w67108864.source := ⟨rfl,rfl⟩
theorem distinct_words_11 : FurtherH11R00.r11w8388608.word≠FurtherH11R05.r11w33554432.word ∧ FurtherH11R00.r11w8388608.word≠FurtherH11R07.r11w67108864.word ∧ FurtherH11R05.r11w33554432.word≠FurtherH11R07.r11w67108864.word := by decide +kernel
theorem proper_11 : ProperMaps (FurtherH11R00.r11w8388608.family FurtherH11R00.r11w8388608_ok 0) (FurtherH11R05.r11w33554432.family FurtherH11R05.r11w33554432_ok 0) ∧
    ProperMaps (FurtherH11R00.r11w8388608.family FurtherH11R00.r11w8388608_ok 0) (FurtherH11R07.r11w67108864.family FurtherH11R07.r11w67108864_ok 0) := by
  have a:=(FurtherH11R00.r11w8388608.proper_alignment FurtherH11R00.r11w8388608_ok 0).symm
  exact ⟨a.trans (FurtherH11R05.r11w33554432.proper_alignment FurtherH11R05.r11w33554432_ok 0),a.trans (FurtherH11R07.r11w67108864.proper_alignment FurtherH11R07.r11w67108864_ok 0)⟩
theorem same_source_37 : FurtherH11R00.r37w16.source=FurtherH11R05.r37w128.source ∧ FurtherH11R05.r37w128.source=FurtherH11R07.r37w256.source := ⟨rfl,rfl⟩
theorem distinct_words_37 : FurtherH11R00.r37w16.word≠FurtherH11R05.r37w128.word ∧ FurtherH11R00.r37w16.word≠FurtherH11R07.r37w256.word ∧ FurtherH11R05.r37w128.word≠FurtherH11R07.r37w256.word := by decide +kernel
theorem proper_37 : ProperMaps (FurtherH11R00.r37w16.family FurtherH11R00.r37w16_ok 0) (FurtherH11R05.r37w128.family FurtherH11R05.r37w128_ok 0) ∧
    ProperMaps (FurtherH11R00.r37w16.family FurtherH11R00.r37w16_ok 0) (FurtherH11R07.r37w256.family FurtherH11R07.r37w256_ok 0) := by
  have a:=(FurtherH11R00.r37w16.proper_alignment FurtherH11R00.r37w16_ok 0).symm
  exact ⟨a.trans (FurtherH11R05.r37w128.proper_alignment FurtherH11R05.r37w128_ok 0),a.trans (FurtherH11R07.r37w256.proper_alignment FurtherH11R07.r37w256_ok 0)⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.same_source_11
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.distinct_words_11
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.proper_11
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.same_source_37
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.distinct_words_37
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.proper_37
