import E01WallDictionaryData
namespace SquareHex.MixedMoves.E01WallDictionary
open Marked.NativeWalls
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
theorem at_24 : (∀ t,D.signs 24 t=true → Side true t (D.vec 24)) ∧
    (∀ e,(h : D.move 24 e<K) → Pull true e (D.vec 24) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_25 : (∀ t,D.signs 25 t=true → Side true t (D.vec 25)) ∧
    (∀ e,(h : D.move 25 e<K) → Pull true e (D.vec 25) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_26 : (∀ t,D.signs 26 t=true → Side true t (D.vec 26)) ∧
    (∀ e,(h : D.move 26 e<K) → Pull true e (D.vec 26) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_27 : (∀ t,D.signs 27 t=true → Side true t (D.vec 27)) ∧
    (∀ e,(h : D.move 27 e<K) → Pull true e (D.vec 27) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_28 : (∀ t,D.signs 28 t=true → Side true t (D.vec 28)) ∧
    (∀ e,(h : D.move 28 e<K) → Pull true e (D.vec 28) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_29 : (∀ t,D.signs 29 t=true → Side true t (D.vec 29)) ∧
    (∀ e,(h : D.move 29 e<K) → Pull true e (D.vec 29) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_30 : (∀ t,D.signs 30 t=true → Side true t (D.vec 30)) ∧
    (∀ e,(h : D.move 30 e<K) → Pull true e (D.vec 30) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_31 : (∀ t,D.signs 31 t=true → Side true t (D.vec 31)) ∧
    (∀ e,(h : D.move 31 e<K) → Pull true e (D.vec 31) (D.vec ⟨_,h⟩)) := by decide +kernel
end
end SquareHex.MixedMoves.E01WallDictionary
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_24
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_25
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_26
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_27
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_28
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_29
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_30
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_31
