import TwinPreviousCensus
import TwinExactBank137
import TwinExactBank139
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins
theorem historical_covers :
    (∀ P : R137.Atom⊕R137.Item→Bool,NativeBank.Good R137.support P ↔
      ∃! i : R137.Setting,NativeBank.expand R137.support (R137.choose i)=P) ∧
    (∀ P : R139.Atom⊕R139.Item→Bool,NativeBank.Good R139.support P ↔
      ∃! i : R139.Setting,NativeBank.expand R139.support (R139.choose i)=P) :=
  ⟨R137.Bank.exactCover,R139.Bank.exactCover⟩
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.historical_covers
