import NativeLiftH09WordSlab0
import NativeLiftH09WordSlab1
import NativeLiftH09WordSlab2
import NativeLiftH09WordSlab3
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H09
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def wordBlock : Fin 19→Fin 10→Nat := ![word0,word1,word2,word3,word4,word5,word6,word7,word8,word9,word10,word11,word12,word13,word14,word15,word16,word17,word18]
def listed (j : Fin 190) := wordBlock ⟨j.val/10,by omega⟩ ⟨j.val%10,by omega⟩
theorem numeric (j : Fin 190) (k : Fin 2) (h : admits k j=true) :
    pulledWord (hd.source (column j)) (table k) (targetWord k) hd.read=listed j := by
  have part (b : Fin 19) (i : Fin 10) (t : Fin 2) : flagBlock b t i=true →
      pulledWord (hd.source (zblock b i)) (table t) (targetWord t) hd.read=wordBlock b i := by
    fin_cases b
    · exact numericPart0 i t
    · exact numericPart1 i t
    · exact numericPart2 i t
    · exact numericPart3 i t
    · exact numericPart4 i t
    · exact numericPart5 i t
    · exact numericPart6 i t
    · exact numericPart7 i t
    · exact numericPart8 i t
    · exact numericPart9 i t
    · exact numericPart10 i t
    · exact numericPart11 i t
    · exact numericPart12 i t
    · exact numericPart13 i t
    · exact numericPart14 i t
    · exact numericPart15 i t
    · exact numericPart16 i t
    · exact numericPart17 i t
    · exact numericPart18 i t
  exact part ⟨j.val/10,by omega⟩ ⟨j.val%10,by omega⟩ k h
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H09
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H09.numeric
