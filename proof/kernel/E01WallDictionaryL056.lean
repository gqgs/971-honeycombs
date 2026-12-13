import E01WallDictionaryData
namespace SquareHex.MixedMoves.E01WallDictionary
open Marked.NativeWalls
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
theorem at_56 : (∀ t,D.signs 56 t=true → Side true t (D.vec 56)) ∧
    (∀ e,(h : D.move 56 e<K) → Pull true e (D.vec 56) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_57 : (∀ t,D.signs 57 t=true → Side true t (D.vec 57)) ∧
    (∀ e,(h : D.move 57 e<K) → Pull true e (D.vec 57) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_58 : (∀ t,D.signs 58 t=true → Side true t (D.vec 58)) ∧
    (∀ e,(h : D.move 58 e<K) → Pull true e (D.vec 58) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_59 : (∀ t,D.signs 59 t=true → Side true t (D.vec 59)) ∧
    (∀ e,(h : D.move 59 e<K) → Pull true e (D.vec 59) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_60 : (∀ t,D.signs 60 t=true → Side true t (D.vec 60)) ∧
    (∀ e,(h : D.move 60 e<K) → Pull true e (D.vec 60) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_61 : (∀ t,D.signs 61 t=true → Side true t (D.vec 61)) ∧
    (∀ e,(h : D.move 61 e<K) → Pull true e (D.vec 61) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_62 : (∀ t,D.signs 62 t=true → Side true t (D.vec 62)) ∧
    (∀ e,(h : D.move 62 e<K) → Pull true e (D.vec 62) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_63 : (∀ t,D.signs 63 t=true → Side true t (D.vec 63)) ∧
    (∀ e,(h : D.move 63 e<K) → Pull true e (D.vec 63) (D.vec ⟨_,h⟩)) := by decide +kernel
end
end SquareHex.MixedMoves.E01WallDictionary
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_56
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_57
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_58
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_59
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_60
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_61
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_62
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_63
