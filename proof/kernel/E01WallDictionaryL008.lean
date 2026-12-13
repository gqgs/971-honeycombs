import E01WallDictionaryData
namespace SquareHex.MixedMoves.E01WallDictionary
open Marked.NativeWalls
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
theorem at_8 : (∀ t,D.signs 8 t=true → Side true t (D.vec 8)) ∧
    (∀ e,(h : D.move 8 e<K) → Pull true e (D.vec 8) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_9 : (∀ t,D.signs 9 t=true → Side true t (D.vec 9)) ∧
    (∀ e,(h : D.move 9 e<K) → Pull true e (D.vec 9) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_10 : (∀ t,D.signs 10 t=true → Side true t (D.vec 10)) ∧
    (∀ e,(h : D.move 10 e<K) → Pull true e (D.vec 10) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_11 : (∀ t,D.signs 11 t=true → Side true t (D.vec 11)) ∧
    (∀ e,(h : D.move 11 e<K) → Pull true e (D.vec 11) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_12 : (∀ t,D.signs 12 t=true → Side true t (D.vec 12)) ∧
    (∀ e,(h : D.move 12 e<K) → Pull true e (D.vec 12) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_13 : (∀ t,D.signs 13 t=true → Side true t (D.vec 13)) ∧
    (∀ e,(h : D.move 13 e<K) → Pull true e (D.vec 13) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_14 : (∀ t,D.signs 14 t=true → Side true t (D.vec 14)) ∧
    (∀ e,(h : D.move 14 e<K) → Pull true e (D.vec 14) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_15 : (∀ t,D.signs 15 t=true → Side true t (D.vec 15)) ∧
    (∀ e,(h : D.move 15 e<K) → Pull true e (D.vec 15) (D.vec ⟨_,h⟩)) := by decide +kernel
end
end SquareHex.MixedMoves.E01WallDictionary
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_8
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_9
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_10
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_11
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_12
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_13
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_14
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_15
