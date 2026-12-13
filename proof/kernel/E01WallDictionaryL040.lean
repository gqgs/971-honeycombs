import E01WallDictionaryData
namespace SquareHex.MixedMoves.E01WallDictionary
open Marked.NativeWalls
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
theorem at_40 : (∀ t,D.signs 40 t=true → Side true t (D.vec 40)) ∧
    (∀ e,(h : D.move 40 e<K) → Pull true e (D.vec 40) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_41 : (∀ t,D.signs 41 t=true → Side true t (D.vec 41)) ∧
    (∀ e,(h : D.move 41 e<K) → Pull true e (D.vec 41) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_42 : (∀ t,D.signs 42 t=true → Side true t (D.vec 42)) ∧
    (∀ e,(h : D.move 42 e<K) → Pull true e (D.vec 42) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_43 : (∀ t,D.signs 43 t=true → Side true t (D.vec 43)) ∧
    (∀ e,(h : D.move 43 e<K) → Pull true e (D.vec 43) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_44 : (∀ t,D.signs 44 t=true → Side true t (D.vec 44)) ∧
    (∀ e,(h : D.move 44 e<K) → Pull true e (D.vec 44) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_45 : (∀ t,D.signs 45 t=true → Side true t (D.vec 45)) ∧
    (∀ e,(h : D.move 45 e<K) → Pull true e (D.vec 45) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_46 : (∀ t,D.signs 46 t=true → Side true t (D.vec 46)) ∧
    (∀ e,(h : D.move 46 e<K) → Pull true e (D.vec 46) (D.vec ⟨_,h⟩)) := by decide +kernel
theorem at_47 : (∀ t,D.signs 47 t=true → Side true t (D.vec 47)) ∧
    (∀ e,(h : D.move 47 e<K) → Pull true e (D.vec 47) (D.vec ⟨_,h⟩)) := by decide +kernel
end
end SquareHex.MixedMoves.E01WallDictionary
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_40
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_41
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_42
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_43
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_44
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_45
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_46
#print axioms SquareHex.MixedMoves.E01WallDictionary.at_47
