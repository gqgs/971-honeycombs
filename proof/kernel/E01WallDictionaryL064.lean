import E01WallDictionaryData
namespace SquareHex.MixedMoves.E01WallDictionary
open Marked.NativeWalls
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
theorem at_64 : (∀ t,D.signs 64 t=true → Side true t (D.vec 64)) ∧
    (∀ e,(h : D.move 64 e<K) → Pull true e (D.vec 64) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_65 : (∀ t,D.signs 65 t=true → Side true t (D.vec 65)) ∧
    (∀ e,(h : D.move 65 e<K) → Pull true e (D.vec 65) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_66 : (∀ t,D.signs 66 t=true → Side true t (D.vec 66)) ∧
    (∀ e,(h : D.move 66 e<K) → Pull true e (D.vec 66) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_67 : (∀ t,D.signs 67 t=true → Side true t (D.vec 67)) ∧
    (∀ e,(h : D.move 67 e<K) → Pull true e (D.vec 67) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_68 : (∀ t,D.signs 68 t=true → Side true t (D.vec 68)) ∧
    (∀ e,(h : D.move 68 e<K) → Pull true e (D.vec 68) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_69 : (∀ t,D.signs 69 t=true → Side true t (D.vec 69)) ∧
    (∀ e,(h : D.move 69 e<K) → Pull true e (D.vec 69) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_70 : (∀ t,D.signs 70 t=true → Side true t (D.vec 70)) ∧
    (∀ e,(h : D.move 70 e<K) → Pull true e (D.vec 70) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_71 : (∀ t,D.signs 71 t=true → Side true t (D.vec 71)) ∧
    (∀ e,(h : D.move 71 e<K) → Pull true e (D.vec 71) (D.vec ⟨_,h⟩)) := by decide +kernel
end
end SquareHex.MixedMoves.E01WallDictionary
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_64
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_65
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_66
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_67
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_68
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_69
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_70
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_71
