import NativeOptionMasks
import NativeE15List0
import NativeE15List1
import NativeE15List2
import NativeE15List3
import NativeE15List4
import NativeE15List5
import NativeE15List6
import NativeE15List7
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
abbrev G := Fin 8
def groups : G→List J := ![rows0,rows1,rows2,rows3,rows4,rows5,rows6,rows7]
def signature : G→Nat := ![1,2,4,7,8,16,32,56]
def sizes : G→Nat := ![871,100,1137,40,1448,364,1356,40]
theorem lengths (g : G) : (groups g).length=sizes g := by
  fin_cases g
  exact length0
  exact length1
  exact length2
  exact length3
  exact length4
  exact length5
  exact length6
  exact length7
theorem unique_rows (g : G) : (groups g).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.Pairwise.imp (fun h=>ne_of_lt h)
  apply List.IsChain.pairwise
  fin_cases g
  exact increasing0
  exact increasing1
  exact increasing2
  exact increasing3
  exact increasing4
  exact increasing5
  exact increasing6
  exact increasing7
def memberMask (g : G) := SquareHex.ReaderMasks.union (fun x : J=>2^x.val) (groups g)
def containsRoot (g : G) (u : U) (k : K) := (signature g).testBit (3*k.val+u.val)
def mixMask (u : U) (k : K) := SquareHex.ReaderMasks.union memberMask ((List.finRange 8).filter fun g=>containsRoot g u k)
theorem disjoint : SquareHex.ReaderMasks.separate memberMask (List.finRange 8)=true := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
