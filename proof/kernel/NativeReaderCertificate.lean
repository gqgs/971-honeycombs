import TwoNativeModels
import NativeReaderRealization

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer
open Set Census Census.Geometry Canonical PairSearch
open SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536

def fastRef : Fin 2→Table (Fin 66) := ![High.fast,Four.fast]
def fastMarks : Fin 2→Fin 66→Bool := ![High.mask,Four.mask]
theorem fastRef_eq (i : Fin 2) : table i=fastRef i := by fin_cases i;exact High.table_eq;exact Four.table_eq
theorem fastMarks_eq (i : Fin 2) : mark i=fastMarks i := by fin_cases i;exact High.bind;exact Four.bind

structure Candidate (n : Nat) where
  source : Table (Fin n)
  word : Nat
  target : Fin 2
  read : Fin n→Fin 66
  forest : FacetForest n
  roots : List (Fin n)

namespace Candidate
variable {n : Nat}
def Check (C : Candidate n) : Prop :=
  C.forest.Check C.source ∧ C.forest.roots=C.roots ∧
  (∀ a,C.word.testBit (C.roots.idxOf (C.forest.root a))=fastMarks C.target (C.read a)) ∧
  (∀ a,C.source.tag a=(fastRef C.target).tag (C.read a)) ∧
  (∀ a r,C.read (C.source.next a r)=(fastRef C.target).next (C.read a) r) ∧
  (∀ a r,C.source.next (C.source.next a r) r=a)
instance (C : Candidate n) : Decidable C.Check := by unfold Check;infer_instance

def reading (C : Candidate n) (h : C.Check) :
    Reader C.source (table C.target) (ConvexRegions.EndpointMarks.erased C.source C.word) (mark C.target) := by
  rw [fastRef_eq,fastMarks_eq]
  refine ⟨C.read,fun a=>Prod.ext (h.2.2.2.1 a) ?_,h.2.2.2.2.1⟩
  change Nat.testBit C.word (facetNumber C.source a)=_
  rw [←C.forest.label_eq h.1 a,FacetForest.label,h.2.1];exact h.2.2.1 a

theorem valid (C : Candidate n) (h : C.Check) : Valid true C.source :=
  E01.ReaderFamilies.valid_of_reader (C.reading h) (NativeTransfer.valid C.target) h.2.2.2.2.2

abbrev bits (C : Candidate n) := ConvexRegions.EndpointMarks.erased C.source C.word
abbrev family (C : Candidate n) (h : C.Check) (root : Fin n) := groupFamily C.source root (C.valid h) C.bits

theorem physical (C : Candidate n) (h : C.Check) (root : Fin n) :
    PhysicalTiling (length true) (region (s:=root) (ok:=C.valid h) C.bits) :=
  reader_physical (C.reading h) root (C.valid h) (NativeTransfer.valid C.target)
    (realized C.target _).physical

theorem proper_alignment (C : Candidate n) (h : C.Check) (root : Fin n) :
    ProperMaps (familyAt C.target 0) (C.family h root) := by
  apply proper_of_fix (turn_fixes C.target)
  exact reader_align (C.reading h) root 0 (C.valid h) (NativeTransfer.valid C.target)
    ⟨_,route_ok C.target _⟩
end Candidate

structure Entry where
  header : Nat
  row : Nat
  n : Nat
  root : Fin n
  candidate : Candidate n
  checked : candidate.Check

end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Candidate.reading
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Candidate.physical
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Candidate.proper_alignment
