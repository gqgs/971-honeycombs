import NativeFacetProductChart
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Certificates
def fingerprint {I : Type} (field : I→Nat) (tests : List I) (w : Nat) : Nat :=
  tests.foldr (fun i v=>2*v+(w.testBit (field i)).toNat) 0
theorem fingerprint_eq {S U : Type} {T : Table S} {V : Table U} {f g a b} {C : Chart T V f g a b}
    {w z : Nat} (h : Agrees C w z) (tests : List (Fin C.tests)) :
    fingerprint C.lhs tests w=fingerprint C.rhs tests z := by
  induction tests with
  | nil=>rfl
  | cons t ts ih=>change 2*fingerprint C.lhs ts w+_=2*fingerprint C.rhs ts z+_; rw [ih,h t]
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Certificates
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Certificates.fingerprint_eq
