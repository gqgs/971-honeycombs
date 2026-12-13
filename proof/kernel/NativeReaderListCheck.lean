import NativeReaderCertificate
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer
open Canonical
noncomputable section
namespace Candidate
variable {n : Nat}

def localOK (C : Candidate n) (a : Fin n) : Prop :=
  (C.forest.root a ≤ a ∧ (∀ r : I4,r≠2 → C.forest.root (C.source.next a r)=C.forest.root a) ∧
    (C.forest.root a=a ∨ C.forest.parent a≠2 ∧ C.forest.height (C.source.next a (C.forest.parent a))<C.forest.height a)) ∧
  C.word.testBit (C.roots.idxOf (C.forest.root a))=fastMarks C.target (C.read a) ∧
  C.source.tag a=(fastRef C.target).tag (C.read a) ∧
  (∀ r,C.read (C.source.next a r)=(fastRef C.target).next (C.read a) r) ∧
  ∀ r,C.source.next (C.source.next a r) r=a
instance (C : Candidate n) (a) : Decidable (C.localOK a) := by unfold localOK;infer_instance
theorem by_list (C : Candidate n) (roots : C.forest.roots=C.roots)
    (verified : (List.finRange n).all (fun a=>decide (C.localOK a))=true) : C.Check := by
  have h (a : Fin n) : C.localOK a := of_decide_eq_true ((List.all_eq_true.mp verified) a (List.mem_finRange _))
  exact ⟨fun a=>(h a).1,roots,fun a=>(h a).2.1,fun a=>(h a).2.2.1,fun a=>(h a).2.2.2.1,fun a=>(h a).2.2.2.2⟩
end Candidate
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer
