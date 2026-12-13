import E01WallDictionaryData
namespace SquareHex.MixedMoves.E01WallDictionary
open Marked.NativeWalls
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
theorem at_72 : (∀ t,D.signs 72 t=true → Side true t (D.vec 72)) ∧
    (∀ e,(h : D.move 72 e<K) → Pull true e (D.vec 72) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_73 : (∀ t,D.signs 73 t=true → Side true t (D.vec 73)) ∧
    (∀ e,(h : D.move 73 e<K) → Pull true e (D.vec 73) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_74 : (∀ t,D.signs 74 t=true → Side true t (D.vec 74)) ∧
    (∀ e,(h : D.move 74 e<K) → Pull true e (D.vec 74) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_75 : (∀ t,D.signs 75 t=true → Side true t (D.vec 75)) ∧
    (∀ e,(h : D.move 75 e<K) → Pull true e (D.vec 75) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_76 : (∀ t,D.signs 76 t=true → Side true t (D.vec 76)) ∧
    (∀ e,(h : D.move 76 e<K) → Pull true e (D.vec 76) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_77 : (∀ t,D.signs 77 t=true → Side true t (D.vec 77)) ∧
    (∀ e,(h : D.move 77 e<K) → Pull true e (D.vec 77) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_78 : (∀ t,D.signs 78 t=true → Side true t (D.vec 78)) ∧
    (∀ e,(h : D.move 78 e<K) → Pull true e (D.vec 78) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_79 : (∀ t,D.signs 79 t=true → Side true t (D.vec 79)) ∧
    (∀ e,(h : D.move 79 e<K) → Pull true e (D.vec 79) (D.vec ⟨_,h⟩)) := by decide +kernel
end
end SquareHex.MixedMoves.E01WallDictionary
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_72
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_73
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_74
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_75
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_76
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_77
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_78
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_79
