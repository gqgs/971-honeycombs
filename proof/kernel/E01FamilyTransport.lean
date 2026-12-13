import E01GroupedRecovery

namespace SquareHex.E01Mass.Centered.Seams
open Set Census.Geometry SquareHex.MixedMoves SquareHex.MixedMoves.Marked SquareHex.MixedMoves.Internal
open SquareHex.MixedMoves.Template SquareHex.KleinNearest
noncomputable section

abbrev nativeFamily (w : Fin 14) (s : Fin 44) :=
  groupFamily (rowTable w) s (row_valid w) (ownerBit w)
abbrev atomFamily (w : Fin 14) (s : Fin 44) := modelFamily (rowTable w) s (row_valid w)
abbrev Packets (w : Fin 14) := ∀ a r,Nonempty (Packet true (rowTable w) a r)
abbrev ConvexOwners (w : Fin 14) (s : Fin 44) :=
  ∀ x : OldFlag w s,Convex ℝ (flat '' groupedBody (ownerBit w) x)

theorem finite_owner_corners {w s} (pk : Packets w) (cv : ConvexOwners w s)
    {B : Set Point} (h : B∈nativeFamily w s) : (corners B).Finite := by
  obtain ⟨x,rfl⟩:=h
  change (corners (groupedBody (ownerBit w) x)).Finite
  rw [grouped_is_placed x pk,←corners_image,transfer_convex x pk (cv x),(reached_hull _ _).2.1]
  exact (reached_hull ..).1.image _

theorem family_recovered {w s} (pk : Packets w) (cv : ConvexOwners w s) :
    allRecovered (nativeFamily w s)=atomFamily w s := by
  ext B;constructor
  · intro h
    obtain ⟨_,⟨x,rfl⟩,inside⟩:=mem_iUnion₂.mp h
    rw [grouped_recovery x pk (cv x)] at inside
    obtain ⟨y,_,rfl⟩:=inside;exact ⟨y,rfl⟩
  · rintro ⟨y,rfl⟩
    refine mem_iUnion₂.mpr ⟨_,mem_range_self (f:=fun x : OldFlag w s=>groupedBody (ownerBit w) x) y,?_⟩
    rw [grouped_recovery y pk (cv y)]
    exact ⟨y,Relation.ReflTransGen.refl,rfl⟩

/-- Every ambient isometry carrying one unmarked native family onto another
carries their whole atomic families as well, for the same isometry. -/
theorem ambient_native_iff_pair {w v s t} (pw : Packets w) (pv : Packets v)
    (cw : ConvexOwners w s) (cv : ConvexOwners v t) (g : Motion) :
    ((fun B : Set Point=>g.toEquiv '' B) '' nativeFamily w s=nativeFamily v t) ↔
      ((fun B : Set Point=>g.toEquiv '' B) '' atomFamily w s=atomFamily v t) ∧
      ((fun B : Set Point=>g.toEquiv '' B) '' nativeFamily w s=nativeFamily v t) := by
  refine ⟨fun h=>⟨?_,h⟩,And.right⟩
  rw [←family_recovered pw cw,←family_recovered pv cv,
    all_recovered_image _ _ (fun _=>finite_owner_corners pw cw),h]

end
end SquareHex.E01Mass.Centered.Seams
#print axioms SquareHex.E01Mass.Centered.Seams.finite_owner_corners
#print axioms SquareHex.E01Mass.Centered.Seams.family_recovered
#print axioms SquareHex.E01Mass.Centered.Seams.ambient_native_iff_pair
