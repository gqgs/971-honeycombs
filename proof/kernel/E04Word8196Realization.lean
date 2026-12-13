import E04Word8192Realization
import E04SeparatedRealizations

namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.Word8196
open Set Census Census.Geometry SquareHex.KleinNearest Canonical KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

abbrev marks := ConvexRegions.EndpointMarks.erased T 8196
def mask (a : Fin 66) := WordFour.mask a || Word8192.mask a
theorem literal_mask : marks=mask := by
  funext a
  change erased T 8196 a=mask a
  rw [table_eq];unfold erased
  rw [←WordFour.forest.label_eq (by decide +kernel : WordFour.forest.Check fast) a]
  exact (by decide +kernel : ∀ a,Nat.testBit 8196 (WordFour.forest.label a)=mask a) a

private def cube (a : Fin 66) := decide (fast.tag a=0)
private theorem invariant : ∀ a r,r≠3 ∨ mask a=true → cube (T.next a r)=cube a := by
  rw [table_eq];decide +kernel
private theorem choice_high : ∀ a,cube a=true → mask a=Word8192.mask a := by decide +kernel
private theorem choice_four : ∀ a,cube a=false → mask a=WordFour.mask a := by decide +kernel

theorem realized : Realized mask := by
  apply realize_separated (by rw [table_eq];unfold erasedSymmetric;decide +kernel)
  intro x
  cases h : cube x.val.1 with
  | false =>
    exact ⟨WordFour.mask,four_realized,choice_four _ h,
      component_agreement (fun a=>cube a=false) choice_four
        (fun a r ha allow=>(invariant a r allow).trans ha) x h⟩
  | true =>
    exact ⟨Word8192.mask,Word8192.realized,choice_high _ h,
      component_agreement (fun a=>cube a=true) choice_high
        (fun a r ha allow=>(invariant a r allow).trans ha) x h⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.Word8196
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.Word8196.literal_mask
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.Word8196.realized
