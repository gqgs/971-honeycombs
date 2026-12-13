import NativeObservableReferences
import NativeCompleteReaders
import NativeLiftH08Complete
import NativeLiftH09Complete
import NativeLiftH10Complete

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch KleinFans Template Internal SquareHex.KleinNearest
open Canonical.ConvexRegions.EndpointMarks SquareHex.EndpointOrbits
noncomputable section
set_option maxRecDepth 65536

namespace Header
variable {n : Nat} (H : Header n)
theorem walk_full (z : Fin n→Fin n) (a : Fin n) (p : List (Fin 3)) :
    stateWalk (H.source z) a (p.map Fin.succ)=walk (H.source id) a p := by
  induction p generalizing a with
  | nil => rfl
  | cons r p ih =>
    change stateWalk _ ((H.source z).next a r.succ) (p.map Fin.succ)=walk _ ((H.source id).next a r.succ) p
    rw [ih];fin_cases r <;> rfl

theorem physical_word_iff {z k w} {root : Fin n} {v : Valid true (H.source z)}
    (s : H.Shared) (unique : ∀ f,Retains (H.source id) (fastRef k) f → f=H.read)
    (reach : ∀ a,∃ w,stateWalk (H.source z) root w=a)
    (E : Evidence (H.source z) root v (erased (H.source z) w))
    (pk : ∀ a r,Nonempty (Packet true (H.source z) a r))
    (bound : w<2^(leaders (facetEdges (H.source z))).length) :
    (∃ g : GroupOfMotions,push g (groupFamily (H.source z) root v (erased (H.source z) w))=familyAt k 0) ↔
      H.Compatible z k ∧ w=pulledWord (H.source z) (table k) (targetWord k) H.read := by
  rw [ambient_iff_reader E pk reach k (decoder k) (separates k)]
  constructor
  · rintro ⟨R⟩
    have comp:=H.compatible_of_reader s unique R
    have raw:=pullReader (H.map_of_compatible s comp) (targetWord k)
    have small : pulledWord (H.source z) (table k) (targetWord k) H.read <
        2^(leaders (facetEdges (H.source z))).length := by
      simpa only [pulledWord,word,List.length_map] using pack_small ((leaders (facetEdges (H.source z))).map (fun i=>erased (table k) (targetWord k) (H.read i)))
    have ur:=H.bounded_reader_unique s unique comp
    refine ⟨comp,ur.unique ⟨bound,⟨R⟩⟩ ⟨small,?_⟩⟩
    rw [target_bits]
    exact ⟨raw⟩
  · rintro ⟨comp,rfl⟩
    rw [target_bits]
    exact ⟨pullReader (H.map_of_compatible s comp) _⟩

end Header

inductive Numbering | h08 | h09 | h10 deriving DecidableEq

namespace Numbering
def head : Numbering → Header 132 | .h08=>H08.hd | .h09=>H09.hd | .h10=>H10.hd
def zero : Numbering → Fin 190→Fin 132→Fin 132 | .h08=>H08.column | .h09=>H09.column | .h10=>H10.column
def accepts : Numbering → Fin 2→Fin 190→Bool | .h08=>H08.admits | .h09=>H09.admits | .h10=>H10.admits

theorem compatible (h : Numbering) (j k) : h.head.Compatible (h.zero j) k ↔ h.accepts k j=true := by
  cases h
  · exact (H08.any_endpoint _ _).symm.trans (H08.archived_iff j k)
  · exact (H09.any_endpoint _ _).symm.trans (H09.archived_iff j k)
  · exact (H10.any_endpoint _ _).symm.trans (H10.archived_iff j k)

abbrev source (h : Numbering) (j) := h.head.source (h.zero j)
abbrev wordAt (h : Numbering) (j k) := pulledWord (h.source j) (table k) (targetWord k) h.head.read

theorem shared (h : Numbering) : h.head.Shared := by
 cases h
 · exact H08.checked
 · exact H09.checked
 · exact H10.checked

theorem unique (h : Numbering) k : ∀ f,Retains (h.head.source id) (fastRef k) f → f=h.head.read := by
 cases h
 · exact H08.unique k
 · exact H09.unique k
 · exact H10.unique k

theorem reaches (h : Numbering) (j) : ∀ a,∃ w,stateWalk (h.source j) 0 w=a := by
 intro a
 cases h
 · exact ⟨_,(H08.hd.walk_full _ 0 (H08.path a)).trans (H08.route_ok a)⟩
 · exact ⟨_,(H09.hd.walk_full _ 0 (H09.path a)).trans (H09.route_ok a)⟩
 · exact ⟨_,(H10.hd.walk_full _ 0 (H10.path a)).trans (H10.route_ok a)⟩

theorem physical_iff (h : Numbering) (j k w) {v : Valid true (h.source j)}
    (E : Evidence (h.source j) 0 v (erased (h.source j) w))
    (pk : ∀ a r,Nonempty (Packet true (h.source j) a r))
    (bound : w<2^(leaders (facetEdges (h.source j))).length) :
    (∃ g : GroupOfMotions,push g (groupFamily (h.source j) 0 v (erased (h.source j) w))=familyAt k 0) ↔
      h.accepts k j=true ∧ w=h.wordAt j k :=
  (h.head.physical_word_iff h.shared (h.unique k) (h.reaches j) E pk bound).trans (and_congr_left' (h.compatible j k))

theorem realizable (h : Numbering) (j k) (yes : h.accepts k j=true)
    (inv : ∀ a r,(h.source j).next ((h.source j).next a r) r=a) (s : Fin 132) :
    ∃ v : Valid true (h.source j),
      PhysicalTiling (length true) (region (s:=s) (ok:=v) (erased (h.source j) (h.wordAt j k))) ∧
      ProperMaps (familyAt k 0) (groupFamily (h.source j) s v (erased (h.source j) (h.wordAt j k))) ∧
      allRecovered (groupFamily (h.source j) s v (erased (h.source j) (h.wordAt j k)))=
        modelFamily (table k) (h.head.read s) (valid k) :=
  realization_of_map k (h.head.map_of_compatible h.shared ((h.compatible j k).mpr yes)) inv s

theorem counts (h : Numbering) :
    (∀ k,((List.finRange 190).filter (h.accepts k)).length=32) ∧
    ((List.finRange 190).filter (fun j=>!(h.accepts 0 j || h.accepts 1 j))).length=126 ∧
    ((List.finRange 190).all (fun j=>!(h.accepts 0 j && h.accepts 1 j)))=true := by
  cases h
  · exact H08.frequencies
  · exact H09.frequencies
  · exact H10.frequencies
end Numbering
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Header.physical_word_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Numbering.physical_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Numbering.realizable
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Numbering.counts
