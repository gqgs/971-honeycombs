import E01WallDictionaryData
namespace SquareHex.MixedMoves.E01WallDictionary
open Marked.NativeWalls
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
theorem at_0 : (∀ t,D.signs 0 t=true → Side true t (D.vec 0)) ∧
    (∀ e,(h : D.move 0 e<K) → Pull true e (D.vec 0) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_1 : (∀ t,D.signs 1 t=true → Side true t (D.vec 1)) ∧
    (∀ e,(h : D.move 1 e<K) → Pull true e (D.vec 1) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_2 : (∀ t,D.signs 2 t=true → Side true t (D.vec 2)) ∧
    (∀ e,(h : D.move 2 e<K) → Pull true e (D.vec 2) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_3 : (∀ t,D.signs 3 t=true → Side true t (D.vec 3)) ∧
    (∀ e,(h : D.move 3 e<K) → Pull true e (D.vec 3) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_4 : (∀ t,D.signs 4 t=true → Side true t (D.vec 4)) ∧
    (∀ e,(h : D.move 4 e<K) → Pull true e (D.vec 4) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_5 : (∀ t,D.signs 5 t=true → Side true t (D.vec 5)) ∧
    (∀ e,(h : D.move 5 e<K) → Pull true e (D.vec 5) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_6 : (∀ t,D.signs 6 t=true → Side true t (D.vec 6)) ∧
    (∀ e,(h : D.move 6 e<K) → Pull true e (D.vec 6) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_7 : (∀ t,D.signs 7 t=true → Side true t (D.vec 7)) ∧
    (∀ e,(h : D.move 7 e<K) → Pull true e (D.vec 7) (D.vec ⟨_,h⟩)) := by decide +kernel
end
end SquareHex.MixedMoves.E01WallDictionary
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_0
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_1
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_2
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_3
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_4
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_5
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_6
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_7
