import E01WallDictionaryData
namespace SquareHex.MixedMoves.E01WallDictionary
open Marked.NativeWalls
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
theorem at_32 : (∀ t,D.signs 32 t=true → Side true t (D.vec 32)) ∧
    (∀ e,(h : D.move 32 e<K) → Pull true e (D.vec 32) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_33 : (∀ t,D.signs 33 t=true → Side true t (D.vec 33)) ∧
    (∀ e,(h : D.move 33 e<K) → Pull true e (D.vec 33) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_34 : (∀ t,D.signs 34 t=true → Side true t (D.vec 34)) ∧
    (∀ e,(h : D.move 34 e<K) → Pull true e (D.vec 34) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_35 : (∀ t,D.signs 35 t=true → Side true t (D.vec 35)) ∧
    (∀ e,(h : D.move 35 e<K) → Pull true e (D.vec 35) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_36 : (∀ t,D.signs 36 t=true → Side true t (D.vec 36)) ∧
    (∀ e,(h : D.move 36 e<K) → Pull true e (D.vec 36) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_37 : (∀ t,D.signs 37 t=true → Side true t (D.vec 37)) ∧
    (∀ e,(h : D.move 37 e<K) → Pull true e (D.vec 37) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_38 : (∀ t,D.signs 38 t=true → Side true t (D.vec 38)) ∧
    (∀ e,(h : D.move 38 e<K) → Pull true e (D.vec 38) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_39 : (∀ t,D.signs 39 t=true → Side true t (D.vec 39)) ∧
    (∀ e,(h : D.move 39 e<K) → Pull true e (D.vec 39) (D.vec ⟨_,h⟩)) := by decide +kernel
end
end SquareHex.MixedMoves.E01WallDictionary
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_32
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_33
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_34
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_35
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_36
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_37
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_38
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_39
