import NativeBankSingletonCompletion
import NativeComponentAssembly
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Packing
open Set _root_.Census _root_.Census.Geometry Canonical KleinFans Template Internal
noncomputable section
variable {A J S : Type} [DecidableEq A] [Fintype J] [Fintype S]
variable {T : Table S} {s : S} {v : Valid true T}
def combine (q : J→Bool) (marks : J→S→Bool) (a : S) : Bool :=
  decide (∃ j,q j=true ∧ marks j a=true)
omit [Fintype S] in
theorem combine_on (q : J→Bool) (marks : J→S→Bool) (a : S) :
    combine q marks a=true ↔ ∃ j,q j=true ∧ marks j a=true := by simp [combine]

/-- A compatible selection of literal cell supports inherits the physical
sections and intrinsic recovery of its individual positive pieces and zero word. -/
theorem assemble (pk : ∀ a r,Nonempty (Packet true T a r))
    (atom : S→A) (support : J→A→Bool) (marks : J→S→Bool) (q : J→Bool)
    (compat : NativeBank.Compatible support q)
    (localMark : ∀ j a,marks j a=true → support j (atom a)=true)
    (sameAtom : ∀ a r,r≠3 → atom (T.next a r)=atom a)
    (inside : ∀ j a,marks j a=true → support j (atom (T.next a 3))=true)
    (zero : SectionEvidence T s v (fun _=>false)) (piece : ∀ j,SectionEvidence T s v (marks j))
    (base : S) (routes : ∀ a,∃ w,PathVertices.walkAway T a w=base) :
    SectionEvidence T s v (combine q marks) := by
  classical
  let P:=NativeBank.expand support q
  have cover := NativeBank.cover_of_disjoint compat
  let part (a : S) : A⊕J := (cover (atom a)).exists.choose
  have owns (a : S) : P (part a)=true ∧ NativeBank.contains support (part a) (atom a)=true :=
    (cover (atom a)).exists.choose_spec
  have unique (a : S) (z : A⊕J) (hp : P z=true) (hm : NativeBank.contains support z (atom a)=true) :
      z=part a := (cover (atom a)).unique ⟨hp,hm⟩ (owns a)
  let layer : A⊕J→S→Bool := Sum.elim (fun _ _=>false) marks
  have eq (a : S) : combine q marks a=layer (part a) a := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      obtain ⟨j,hj,hb⟩:=(combine_on ..).mp h
      rw [←unique a (.inr j) hj (localMark j a hb)]
      exact hb
    · intro h
      apply (combine_on ..).mpr
      obtain ⟨hp,_⟩:=owns a
      cases e : part a with
      | inl b => rw [e] at h; exact Bool.noConfusion h
      | inr j => rw [e] at hp h; exact ⟨j,hp,h⟩
  have stable (a : S) (r : I4) (allowed : r≠3 ∨ combine q marks a=true) : part (T.next a r)=part a := by
    rcases allowed with h|h
    · exact (unique _ _ (owns a).1 ((sameAtom a r h).symm ▸ (owns a).2)).symm
    · by_cases e : r=3
      · subst r
        obtain ⟨j,hj,hb⟩:=(combine_on ..).mp h
        exact (unique _ (.inr j) hj (inside j a hb)).symm.trans (unique a (.inr j) hj (localMark j a hb))
      · exact (unique _ _ (owns a).1 ((sameAtom a r e).symm ▸ (owns a).2)).symm
  have sym : erasedSymmetric (V:=T) (combine q marks) := by
    intro a;apply Bool.eq_iff_iff.mpr
    simp only [combine_on]
    constructor <;> rintro ⟨j,hj,hb⟩
    · exact ⟨j,hj,((piece j).sym a) ▸ hb⟩
    · exact ⟨j,hj,((piece j).sym a).symm ▸ hb⟩
  apply assemble_sections pk sym part layer eq stable _ base routes
  rintro (a|j)
  · exact zero
  · exact piece j

def wordUnion {n : Nat} (q : Fin n→Bool) (w : Fin n→Nat) (js : List (Fin n)) : Nat :=
  js.foldr (fun j x=>if q j then w j ||| x else x) 0
theorem union_bit {n : Nat} (q : Fin n→Bool) (w : Fin n→Nat) (js : List (Fin n)) (f : Nat) :
    (wordUnion q w js).testBit f=true ↔ ∃ j∈js,q j=true ∧ (w j).testBit f=true := by
  induction js with
  | nil => simp [wordUnion]
  | cons j js ih =>
    cases e : q j <;> simp [wordUnion,List.foldr,e,Nat.testBit_or] at ih ⊢ <;> aesop
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Packing
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Packing.assemble
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Packing.union_bit
