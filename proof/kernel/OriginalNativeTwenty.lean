import LongNativeTenClasses

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.OriginalTwenty
open Set _root_.Census _root_.Census.Geometry Canonical Internal SquareHex.KleinNearest
open SquareHex.E01Mass.Centered.Seams
noncomputable section
set_option maxRecDepth 65536

abbrev Original := (Fin 14 ⊕ Fin 4) ⊕ Fin 2

def index : Original→Census.Settings 16
  | .inl (.inl i) => .inl (.inl (.inl (.inl i)))
  | .inl (.inr i) => .inl (.inl (.inr i))
  | .inr i => .inl (.inr i)

abbrev key (x : Original) := Census.label entry (index x)
abbrev full := Setoid.comap index (Census.ambient entry)
abbrev proper := Setoid.comap index (Census.proper entry)

theorem onto : Function.Surjective key := by
  intro k
  cases k with
  | inr j => exact ⟨.inr j,rfl⟩
  | inl k =>
    cases k with
    | inr j => exact ⟨.inl (.inr j),rfl⟩
    | inl j =>
      refine ⟨.inl (.inl ((![0,2,7,10] : Fin 4→Fin 14) j)),?_⟩
      change Sum.inl (Sum.inl (Language.label ((![0,2,7,10] : Fin 4→Fin 14) j)))=Sum.inl (Sum.inl j)
      fin_cases j <;> decide +kernel

theorem original_twenty_physical_ten_classes :
    (∀ a : Original, ∃ (I : Type) (B : I→Set Triple),
      PhysicalTiling (length true) B ∧ Census.family entry (index a)=bodyFamily B) ∧
    Nat.card Original=20 ∧ Nat.card (Quotient full)=10 ∧ Nat.card (Quotient proper)=10 := by
  have h : full=Setoid.ker key := Setoid.ext (fun a b=>Census.full_iff entry (index a) (index b))
  have count : Nat.card (Quotient full)=10 := by
    rw [h]
    exact (Nat.card_congr (Setoid.quotientKerEquivOfSurjective key onto)).trans (by simp [Census.Key])
  exact ⟨fun a=>fifty_six_physical_ten_classes.1 (index a),by simp [Original],count,
    (show proper=full from congrArg (Setoid.comap index) (Census.equal_setoids entry)) ▸ count⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.OriginalTwenty
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.OriginalTwenty.original_twenty_physical_ten_classes
