import E01WallDictionaryData
namespace SquareHex.MixedMoves.E01WallDictionary
open Marked.NativeWalls
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
theorem at_88 : (∀ t,D.signs 88 t=true → Side true t (D.vec 88)) ∧
    (∀ e,(h : D.move 88 e<K) → Pull true e (D.vec 88) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_89 : (∀ t,D.signs 89 t=true → Side true t (D.vec 89)) ∧
    (∀ e,(h : D.move 89 e<K) → Pull true e (D.vec 89) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_90 : (∀ t,D.signs 90 t=true → Side true t (D.vec 90)) ∧
    (∀ e,(h : D.move 90 e<K) → Pull true e (D.vec 90) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_91 : (∀ t,D.signs 91 t=true → Side true t (D.vec 91)) ∧
    (∀ e,(h : D.move 91 e<K) → Pull true e (D.vec 91) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_92 : (∀ t,D.signs 92 t=true → Side true t (D.vec 92)) ∧
    (∀ e,(h : D.move 92 e<K) → Pull true e (D.vec 92) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_93 : (∀ t,D.signs 93 t=true → Side true t (D.vec 93)) ∧
    (∀ e,(h : D.move 93 e<K) → Pull true e (D.vec 93) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_94 : (∀ t,D.signs 94 t=true → Side true t (D.vec 94)) ∧
    (∀ e,(h : D.move 94 e<K) → Pull true e (D.vec 94) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_95 : (∀ t,D.signs 95 t=true → Side true t (D.vec 95)) ∧
    (∀ e,(h : D.move 95 e<K) → Pull true e (D.vec 95) (D.vec ⟨_,h⟩)) := by decide +kernel
end
end SquareHex.MixedMoves.E01WallDictionary
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_88
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_89
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_90
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_91
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_92
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_93
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_94
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_95
