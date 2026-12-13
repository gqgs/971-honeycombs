import SmallActualMirrors
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch Internal
open private turn_between from SmallActualMirrors
noncomputable section
theorem no_split_at_cube {S} [Fintype S] (T : Table S) (s : S) (v : Valid true T) (w : List I4)
    (reach : stateWalk T s w=T.next s 2) (par : ∀ e,(letters T s w).count e%2=0)
    (cube : code true T s 2=2) (m : S→Bool) (Y : Set (Set Point))
    (h : Census.FullMaps (groupFamily T s v m) Y) : ProperMaps (groupFamily T s v m) Y := by
  let I : Reader T T m m := ⟨id,fun _=>rfl,fun _ _=>rfl⟩
  apply mirror_upgrade _ h
  exact ⟨groupFamily T (T.next s 2) v m,(aligned_even I _ s v v w reach par).symm,
    turn_between I _ s v v rfl cube⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.no_split_at_cube
