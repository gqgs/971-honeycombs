import NativeLiftH08Binding
import NativeLiftH09Binding
import NativeLiftH10Binding
import NativeLiftH08Inverses
import NativeLiftH09Inverses
import NativeLiftH10Inverses

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Numbering
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch KleinFans Template Internal SquareHex.KleinNearest
open Canonical.ConvexRegions.EndpointMarks SquareHex.EndpointOrbits
noncomputable section

def literal : Numbering→Fin 190→Nat | .h08=>H08.listed | .h09=>H09.listed | .h10=>H10.listed

theorem numerical (h : Numbering) (j k) (yes : h.accepts k j=true) : h.wordAt j k=h.literal j := by
  cases h
  · exact H08.numeric j k yes
  · exact H09.numeric j k yes
  · exact H10.numeric j k yes

theorem involutive (h : Numbering) (j) : ∀ a r,(h.source j).next ((h.source j).next a r) r=a := by
  intro a r
  fin_cases r
  · cases h
    · exact H08.column_inverse j a
    · exact H09.column_inverse j a
    · exact H10.column_inverse j a
  · exact (h.shared 0 a).2.2.2.2.2.2.1
  · exact (h.shared 0 a).2.2.2.2.2.2.2.1
  · exact (h.shared 0 a).2.2.2.2.2.2.2.2

theorem positive (h : Numbering) (j k) (yes : h.accepts k j=true) (s : Fin 132) :
    ∃ v : Valid true (h.source j),
      PhysicalTiling (length true) (region (s:=s) (ok:=v) (erased (h.source j) (h.literal j))) ∧
      ProperMaps (familyAt k 0) (groupFamily (h.source j) s v (erased (h.source j) (h.literal j))) ∧
      allRecovered (groupFamily (h.source j) s v (erased (h.source j) (h.literal j)))=
        modelFamily (table k) (h.head.read s) (valid k) := by
  rw [←h.numerical j k yes]
  exact h.realizable j k yes (h.involutive j) s

theorem ambient_literal_iff (h : Numbering) (j k w) {v : Valid true (h.source j)}
    (E : Evidence (h.source j) 0 v (erased (h.source j) w))
    (pk : ∀ a r,Nonempty (Packet true (h.source j) a r))
    (bound : w<2^(leaders (facetEdges (h.source j))).length) :
    (∃ g : GroupOfMotions,push g (groupFamily (h.source j) 0 v (erased (h.source j) w))=familyAt k 0) ↔
      h.accepts k j=true ∧ w=h.literal j := by
  rw [h.physical_iff j k w E pk bound]
  exact and_congr_right (fun yes=>by rw [h.numerical j k yes])

theorem proper_literal_iff (h : Numbering) (j k w) {v : Valid true (h.source j)}
    (E : Evidence (h.source j) 0 v (erased (h.source j) w))
    (pk : ∀ a r,Nonempty (Packet true (h.source j) a r))
    (bound : w<2^(leaders (facetEdges (h.source j))).length) :
    ProperMaps (groupFamily (h.source j) 0 v (erased (h.source j) w)) (familyAt k 0) ↔
      h.accepts k j=true ∧ w=h.literal j := by
  constructor
  · rintro ⟨g,p,_⟩;exact (h.ambient_literal_iff j k w E pk bound).mp ⟨g,p⟩
  · rintro ⟨yes,rfl⟩
    obtain ⟨_,_,g,_⟩:=h.positive j k yes 0
    exact g.symm

end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Numbering
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Numbering.involutive
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Numbering.positive
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Numbering.ambient_literal_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Numbering.proper_literal_iff
