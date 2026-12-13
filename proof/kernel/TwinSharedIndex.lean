import TwinNativeQuotients
import NativeMinimumFlagStates
import E08Row12Census
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sharedSlot (k : Code) : Fin 9 := ⟨(Fields.digit 4 0x800000000000000000000070000000000000000000006000000000000000000000000050000000000000000000000400000000000000000000003000000000000000000000000002000000000000000000000001000000000000000000000000 k.val)%9,Nat.mod_lt _ (by decide)⟩
def fresh (k : Code) := decide (shared (sharedSlot k)≠k)
theorem shared_true : ∀ j : Fin 9,fresh (shared j)=false := by decide +kernel
theorem fresh_false {k} (h : fresh k=false) : shared (sharedSlot k)=k := by simpa [fresh] using h
def oldIndex : Fin 9→OldIndex := (fun i=>(#[0,12,15,10,13,16,11,14,17])[i.val]!)
theorem inrange : ∀ j : Fin 9,key137 (repIndex (shared j))=shared j := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.shared_true
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.fresh_false
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.inrange
