import TwinPositive
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins
open private allBelow_spec from FrontierPackedReader
theorem compareBits_complete {n : Nat} [NeZero n] {l r : Fin n→Nat} {w z : Nat}
    (h : ∀ i : Fin n,w.testBit (l i)=z.testBit (r i)) : compareBits l r w z=true := by
  let f (j : Nat):=let k : Fin n:=⟨j%n,Nat.mod_lt _ (NeZero.pos n)⟩;w.testBit (l k)==z.testBit (r k)
  have yes (j : Nat) : f j=true := by simp [f,h]
  have eq (t : Nat) : Packed.allBelow f t=true := by induction t with | zero=>rfl | succ t ih=>simp [Packed.allBelow,ih,yes]
  exact eq n
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins
