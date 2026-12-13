import NativeReaderWordBinding
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch Internal
open Canonical.ConvexRegions.EndpointMarks SquareHex.EndpointOrbits
noncomputable section
variable {n : Nat} {U : Type*}

def allowedWords (T : Table (Fin n)) (V : Table U) (mark : U→Bool) : Finset Nat := by
  classical
  exact (Finset.range (2^(leaders (facetEdges T)).length)).filter
    (fun w=>Nonempty (Reader T V (erased T w) mark))

theorem mem_allowed (T : Table (Fin n)) (V : Table U) (m : U→Bool) (w : Nat) :
    w∈allowedWords T V m ↔ w<2^(leaders (facetEdges T)).length ∧ Nonempty (Reader T V (erased T w) m) := by
  classical
  simp [allowedWords]

theorem read_walk {T : Table (Fin n)} {V : Table U} {m v}
    (R : Reader T V m v) (a) (w : List I4) :
    R.read (stateWalk T a w)=stateWalk V (R.read a) w := by
  induction w generalizing a with
  | nil=>rfl
  | cons r w ih=> exact (ih (T.next a r)).trans (congrArg (fun b=>stateWalk V b w) (R.step a r))

theorem root_word_bound {T : Table (Fin n)} {V : Table U} (m : U→Bool)
    (s : Fin n) (reach : ∀ a,∃ w,stateWalk T s w=a) (roots : Finset U)
    (images : ∀ w (R : Reader T V (erased T w) m), R.read s∈roots) :
    (allowedWords T V m).card ≤ roots.card := by
  classical
  let A:=allowedWords T V m
  let chosen (w : A) := Classical.choice (((mem_allowed T V m w.val).mp w.property).2)
  let ix (w : A) : roots := ⟨(chosen w).read s,images _ _⟩
  have injective : Function.Injective ix := by
    intro a b eq
    have root : (chosen a).read s=(chosen b).read s := congrArg Subtype.val eq
    apply Subtype.ext
    apply bounded_ext T ((mem_allowed ..).mp a.property).1 ((mem_allowed ..).mp b.property).1
    intro x
    obtain ⟨p,hp⟩:=reach x
    have same : (chosen a).read x=(chosen b).read x := by
      rw [←hp,read_walk,read_walk,root]
    exact (congrArg Prod.snd ((chosen a).obs x)).trans
      ((congrArg m same).trans (congrArg Prod.snd ((chosen b).obs x)).symm)
  simpa only [Fintype.card_coe,A] using Fintype.card_le_of_injective ix injective

theorem candidate_allowed {n : Nat} (C : Candidate n) (h : C.Check) (small : C.word<2^C.roots.length) :
    C.word∈allowedWords C.source (table C.target) (mark C.target) := by
  apply (mem_allowed ..).2
  refine ⟨?_,⟨C.reading h⟩⟩
  have roots : leaders (facetEdges C.source)=C.roots := by
    change (List.finRange n).filter _=C.roots
    rw [←h.2.1]
    apply List.filter_congr
    intro i _
    have eq : key (facetEdges C.source) i=C.forest.root i:=C.forest.keys h.1 i
    rw [eq]
  rw [roots];exact small
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.root_word_bound
