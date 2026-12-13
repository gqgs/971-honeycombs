import E01WallDictionaryData
namespace SquareHex.MixedMoves.E01WallDictionary
open Marked.NativeWalls
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
theorem at_48 : (∀ t,D.signs 48 t=true → Side true t (D.vec 48)) ∧
    (∀ e,(h : D.move 48 e<K) → Pull true e (D.vec 48) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_49 : (∀ t,D.signs 49 t=true → Side true t (D.vec 49)) ∧
    (∀ e,(h : D.move 49 e<K) → Pull true e (D.vec 49) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_50 : (∀ t,D.signs 50 t=true → Side true t (D.vec 50)) ∧
    (∀ e,(h : D.move 50 e<K) → Pull true e (D.vec 50) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_51 : (∀ t,D.signs 51 t=true → Side true t (D.vec 51)) ∧
    (∀ e,(h : D.move 51 e<K) → Pull true e (D.vec 51) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_52 : (∀ t,D.signs 52 t=true → Side true t (D.vec 52)) ∧
    (∀ e,(h : D.move 52 e<K) → Pull true e (D.vec 52) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_53 : (∀ t,D.signs 53 t=true → Side true t (D.vec 53)) ∧
    (∀ e,(h : D.move 53 e<K) → Pull true e (D.vec 53) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_54 : (∀ t,D.signs 54 t=true → Side true t (D.vec 54)) ∧
    (∀ e,(h : D.move 54 e<K) → Pull true e (D.vec 54) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_55 : (∀ t,D.signs 55 t=true → Side true t (D.vec 55)) ∧
    (∀ e,(h : D.move 55 e<K) → Pull true e (D.vec 55) (D.vec ⟨_,h⟩)) := by decide +kernel
end
end SquareHex.MixedMoves.E01WallDictionary
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_48
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_49
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_50
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_51
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_52
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_53
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_54
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_55
