import E01WallDictionaryData
namespace SquareHex.MixedMoves.E01WallDictionary
open Marked.NativeWalls
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
theorem at_96 : (∀ t,D.signs 96 t=true → Side true t (D.vec 96)) ∧
    (∀ e,(h : D.move 96 e<K) → Pull true e (D.vec 96) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_97 : (∀ t,D.signs 97 t=true → Side true t (D.vec 97)) ∧
    (∀ e,(h : D.move 97 e<K) → Pull true e (D.vec 97) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_98 : (∀ t,D.signs 98 t=true → Side true t (D.vec 98)) ∧
    (∀ e,(h : D.move 98 e<K) → Pull true e (D.vec 98) (D.vec ⟨_,h⟩)) := by decide +kernel
end
end SquareHex.MixedMoves.E01WallDictionary
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_96
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_97
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_98
