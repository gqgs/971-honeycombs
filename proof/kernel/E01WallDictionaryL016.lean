import E01WallDictionaryData
namespace SquareHex.MixedMoves.E01WallDictionary
open Marked.NativeWalls
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
theorem at_16 : (∀ t,D.signs 16 t=true → Side true t (D.vec 16)) ∧
    (∀ e,(h : D.move 16 e<K) → Pull true e (D.vec 16) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_17 : (∀ t,D.signs 17 t=true → Side true t (D.vec 17)) ∧
    (∀ e,(h : D.move 17 e<K) → Pull true e (D.vec 17) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_18 : (∀ t,D.signs 18 t=true → Side true t (D.vec 18)) ∧
    (∀ e,(h : D.move 18 e<K) → Pull true e (D.vec 18) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_19 : (∀ t,D.signs 19 t=true → Side true t (D.vec 19)) ∧
    (∀ e,(h : D.move 19 e<K) → Pull true e (D.vec 19) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_20 : (∀ t,D.signs 20 t=true → Side true t (D.vec 20)) ∧
    (∀ e,(h : D.move 20 e<K) → Pull true e (D.vec 20) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_21 : (∀ t,D.signs 21 t=true → Side true t (D.vec 21)) ∧
    (∀ e,(h : D.move 21 e<K) → Pull true e (D.vec 21) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_22 : (∀ t,D.signs 22 t=true → Side true t (D.vec 22)) ∧
    (∀ e,(h : D.move 22 e<K) → Pull true e (D.vec 22) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_23 : (∀ t,D.signs 23 t=true → Side true t (D.vec 23)) ∧
    (∀ e,(h : D.move 23 e<K) → Pull true e (D.vec 23) (D.vec ⟨_,h⟩)) := by decide +kernel
end
end SquareHex.MixedMoves.E01WallDictionary
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_16
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_17
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_18
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_19
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_20
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_21
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_22
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_23
