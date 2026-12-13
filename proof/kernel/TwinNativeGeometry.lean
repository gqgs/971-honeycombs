import TwinProduct137x137Physical
import TwinProduct137x139Physical
import TwinProduct139x139Physical
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins
open Set _root_.Census _root_.Census.Geometry Canonical
abbrev Settings := R137.Setting ⊕ R139.Setting
def bodies : Settings→Set (Set Point) := Sum.elim (fun i=>R137.fam (R137.word i)) (fun j=>R139.fam (R139.word j))
def test : Settings→Settings→Prop
  | .inl i,.inl j => P137x137.test (R137.word i) (R137.word j)
  | .inl i,.inr j => P137x139.test (R137.word i) (R139.word j)
  | .inr i,.inl j => P137x139.test (R137.word j) (R139.word i)
  | .inr i,.inr j => P139x139.test (R139.word i) (R139.word j)
theorem realized (x : Settings) : Small.Physical (bodies x) := by
  rcases x with i|i
  · exact R137.physical i
  · exact R139.physical i
theorem full_iff (x y : Settings) : Census.FullMaps (bodies x) (bodies y) ↔ test x y := by
  rcases x with i|i <;> rcases y with j|j
  · exact P137x137.full i j
  · exact P137x139.full i j
  · have rev {X Y} : Census.FullMaps X Y → Census.FullMaps Y X := by
      rintro ⟨g,rfl⟩;exact ⟨g⁻¹,by rw [←push_mul,inv_mul_cancel,push_one]⟩
    exact ⟨fun h=>(P137x139.full j i).mp (rev h),fun h=>rev ((P137x139.full j i).mpr h)⟩
  · exact P139x139.full i j
theorem proper_iff (x y : Settings) : ProperMaps (bodies x) (bodies y) ↔ test x y := by
  rcases x with i|i <;> rcases y with j|j
  · exact P137x137.proper i j
  · exact P137x139.proper i j
  · exact ⟨fun h=>(P137x139.proper j i).mp h.symm,fun h=>((P137x139.proper j i).mpr h).symm⟩
  · exact P139x139.proper i j
theorem presentations : Nat.card Settings=1674 := by simp [Settings,R137.Setting,R139.Setting]
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.realized
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.full_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.proper_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.presentations
