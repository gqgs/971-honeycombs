import E01AllRowGeometry
import E01LocalConvexity
import E01LanguageEquivalence

namespace SquareHex.E01Mass.Centered.Seams
open Set Census.Geometry SquareHex.MixedMoves SquareHex.MixedMoves.Marked SquareHex.MixedMoves.Internal
open SquareHex.MixedMoves.Marked.NativeWalls SquareHex.KleinNearest
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem row_symmetric (w : Fin 14) : erasedSymmetric (V:=rowTable w) (ownerBit w) := by
  exact (by decide +kernel : ∀ (v : Fin 14) (a : Fin 44),
    ownerBit v (next v a 3)=ownerBit v a) w

theorem all_convex_owners (w : Fin 14) (s : Fin 44) : ConvexOwners w s :=
  E01LocalFill.convex_group (row_packets w) (row_symmetric w) (row_supports w s)

/-- For all 616 roots, including every multiple-atom root, the placed union
itself is the closed hull of exactly the attained sites. -/
theorem all_roots_fill (w : Fin 14) (a : Fin 44) :
    reachedUnion w a=body (reachedSites w a) :=
  let x:OldFlag w a:=(registered true (rowTable w) a (row_valid w)).rootLabel
  transfer_convex x (row_packets w) (all_convex_owners w a x)

theorem all_roots_recovered (w : Fin 14) (a : Fin 44) :
    corners (reachedUnion w a)=reachedSites w a ∧ recovered (reachedUnion w a)=reachedAtoms w a := by
  apply recovered_retained
  rw [all_roots_fill,flat_body];apply convex_convexHull

/-- Write the registered body in its original initial flag's Klein chart. -/
theorem registered_region {w s} (x : OldFlag w s) :
    flat '' groupedBody (ownerBit w) x=flat '' ((oldPose x).toEquiv '' reachedUnion w x.val.1) :=
  congrArg (fun A : Set Point=>flat '' A) (grouped_is_placed x (row_packets w))

theorem registered_subdivision {w s} (x : OldFlag w s) :
    recovered (groupedBody (ownerBit w) x)=modeledBody '' {y : OldFlag w s | Owner x y} :=
  grouped_recovery x (row_packets w) (all_convex_owners w s x)

theorem all_native_transporters (w v : Fin 14) (s t : Fin 44) (g : Motion) :
    ((fun B : Set Point=>g.toEquiv '' B) '' nativeFamily w s=nativeFamily v t) ↔
      ((fun B : Set Point=>g.toEquiv '' B) '' atomFamily w s=atomFamily v t) ∧
      ((fun B : Set Point=>g.toEquiv '' B) '' nativeFamily w s=nativeFamily v t) :=
  ambient_native_iff_pair (row_packets w) (row_packets v) (all_convex_owners w s) (all_convex_owners v t) g

/-- Among these fourteen developments, losing the atom marks preserves
exactly the four observed full ambient equivalence classes. -/
theorem native_iff_label (w v : Fin 14) : Language.NativeEquivalent w v ↔ Language.label w=Language.label v :=
  ⟨Language.label_of_equivalent (row_packets w) (row_packets v)
    (all_convex_owners w 0) (all_convex_owners v 0) (row_symmetric w) (row_symmetric v)
    (row_supports w 0) (row_supports v 0),Language.equivalent_of_label (row_packets w) (row_packets v)⟩

def nativeSetoid : Setoid (Fin 14) where
  r:=Language.NativeEquivalent
  iseqv:=⟨fun w=>(native_iff_label w w).mpr rfl,fun h=>(native_iff_label ..).mpr ((native_iff_label ..).mp h).symm,
    fun h k=>(native_iff_label ..).mpr (((native_iff_label ..).mp h).trans ((native_iff_label ..).mp k))⟩

def nativeClassEquiv : Quotient nativeSetoid ≃ Fin 4 := by
  let f : Quotient nativeSetoid→Fin 4 := Quotient.lift Language.label (fun _ _ h=>(native_iff_label ..).mp h)
  apply Equiv.ofBijective f
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ i=>induction b using Quotient.inductionOn with
      | _ j=>exact fun e=>Quotient.sound ((native_iff_label i j).mpr e)
  · intro k
    obtain ⟨i,hi⟩:=(by decide +kernel : ∀ j,∃ i,Language.label i=j) k
    exact ⟨Quotient.mk _ i,hi⟩

theorem four_native_classes : Nat.card (Quotient nativeSetoid)=4 :=
  (Nat.card_congr nativeClassEquiv).trans (Nat.card_fin 4)

end
end SquareHex.E01Mass.Centered.Seams
#print axioms SquareHex.E01Mass.Centered.Seams.row_symmetric
#print axioms SquareHex.E01Mass.Centered.Seams.all_convex_owners
#print axioms SquareHex.E01Mass.Centered.Seams.all_roots_fill
#print axioms SquareHex.E01Mass.Centered.Seams.all_roots_recovered
#print axioms SquareHex.E01Mass.Centered.Seams.registered_region
#print axioms SquareHex.E01Mass.Centered.Seams.registered_subdivision
#print axioms SquareHex.E01Mass.Centered.Seams.all_native_transporters
#print axioms SquareHex.E01Mass.Centered.Seams.native_iff_label
#print axioms SquareHex.E01Mass.Centered.Seams.nativeClassEquiv
#print axioms SquareHex.E01Mass.Centered.Seams.four_native_classes
