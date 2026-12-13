import E01WallDictionaryData
namespace SquareHex.MixedMoves.E01WallDictionary
open Marked.NativeWalls
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
theorem at_80 : (∀ t,D.signs 80 t=true → Side true t (D.vec 80)) ∧
    (∀ e,(h : D.move 80 e<K) → Pull true e (D.vec 80) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_81 : (∀ t,D.signs 81 t=true → Side true t (D.vec 81)) ∧
    (∀ e,(h : D.move 81 e<K) → Pull true e (D.vec 81) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_82 : (∀ t,D.signs 82 t=true → Side true t (D.vec 82)) ∧
    (∀ e,(h : D.move 82 e<K) → Pull true e (D.vec 82) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_83 : (∀ t,D.signs 83 t=true → Side true t (D.vec 83)) ∧
    (∀ e,(h : D.move 83 e<K) → Pull true e (D.vec 83) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_84 : (∀ t,D.signs 84 t=true → Side true t (D.vec 84)) ∧
    (∀ e,(h : D.move 84 e<K) → Pull true e (D.vec 84) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_85 : (∀ t,D.signs 85 t=true → Side true t (D.vec 85)) ∧
    (∀ e,(h : D.move 85 e<K) → Pull true e (D.vec 85) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_86 : (∀ t,D.signs 86 t=true → Side true t (D.vec 86)) ∧
    (∀ e,(h : D.move 86 e<K) → Pull true e (D.vec 86) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_87 : (∀ t,D.signs 87 t=true → Side true t (D.vec 87)) ∧
    (∀ e,(h : D.move 87 e<K) → Pull true e (D.vec 87) (D.vec ⟨_,h⟩)) := by decide +kernel
end
end SquareHex.MixedMoves.E01WallDictionary
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_80
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_81
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_82
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_83
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_84
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_85
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_86
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_87
