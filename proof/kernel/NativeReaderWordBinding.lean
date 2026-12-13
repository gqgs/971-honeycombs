import NativeReaderClassification
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch Internal
open Canonical.ConvexRegions.EndpointMarks SquareHex.EndpointOrbits
noncomputable section
set_option maxRecDepth 65536

theorem table_eq' {n : Nat} {T V : Table (Fin n)} (tags : ∀ a,T.tag a=V.tag a)
    (steps : ∀ a r,T.next a r=V.next a r) : T=V :=
  congrArg₂ Table.mk (funext tags) (funext fun a=>funext (steps a))

theorem literal_of_candidate {n : Nat} (H : Header n) (s : H.Shared) {k : Fin 2}
    (unique : ∀ f,Retains (H.source id) (fastRef k) f → f=H.read)
    (C : Candidate n) (ok : C.Check) (j : Fin 190) (z : Fin 190→Fin n→Fin n)
    (eq : C.source=H.source (z j)) (kt : C.target=k)
    (small : C.word<2^C.roots.length) :
    pulledWord (H.source (z j)) (table k) (targetWord k) H.read=C.word := by
  have sameRoots : leaders (facetEdges C.source)=C.roots := by
    change (List.finRange n).filter _=C.roots
    rw [←ok.2.1]
    apply List.filter_congr
    intro i _
    have q : key (facetEdges C.source) i=C.forest.root i := C.forest.keys ok.1 i
    rw [q]
  have bound : C.word<2^(leaders (facetEdges (H.source (z j)))).length := by
    rw [←eq,sameRoots];exact small
  obtain ⟨R⟩ : Nonempty (Reader (H.source (z j)) (table k) (erased (H.source (z j)) C.word) (mark k)) := by
    rw [←eq,←kt];exact ⟨C.reading ok⟩
  have comp:=H.compatible_of_reader s unique R
  have raw:=pullReader (H.map_of_compatible s comp) (targetWord k)
  have small' : pulledWord (H.source (z j)) (table k) (targetWord k) H.read <
        2^(leaders (facetEdges (H.source (z j)))).length := by
    simpa only [pulledWord,word,List.length_map] using pack_small ((leaders (facetEdges (H.source (z j)))).map (fun i=>erased (table k) (targetWord k) (H.read i)))
  apply (H.bounded_reader_unique s unique comp).unique (⟨small',?_⟩) (⟨bound,⟨R⟩⟩)
  rw [target_bits];exact ⟨raw⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.literal_of_candidate
