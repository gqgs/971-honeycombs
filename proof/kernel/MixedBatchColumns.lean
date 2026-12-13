import MixedBatchProjections
import MixedEdgeCompletions

/-! An entire batch can prove validity and both lower-rank packets from its
transposed endpoint columns. The checks are on integer masks, independently
of the number of archive rows or the choice-menu encoding. -/
namespace SquareHex.MixedMoves.Batch
open Template VertexCompletions EdgeCompletions
variable {S : Type*} [DecidableEq S]

def subsetBits (a b : Nat) := decide (a &&& b=a)

theorem subset_bit {a b i : Nat} (h : subsetBits a b=true) (bit : a.testBit i=true) : b.testBit i=true := by
  have eq : a &&& b=a := of_decide_eq_true h
  have atBit := congrArg (fun v : Nat=>v.testBit i) eq
  simpa [bit] using atBit

def checkColumn (V : Table S) (cols : S→List (S×Nat)) (full : Nat) (s : S) : Bool :=
  let xs := cols s
  disjoint xs && decide (unionBits (xs.map Prod.snd)=full) && xs.all (fun p=>
    decide (V.tag p.1=V.tag s) && subsetBits p.2 (edgeBits (cols p.1) s) &&
    subsetBits p.2 (edgeBits (cols (V.next s 2)) (V.next p.1 2)) &&
    subsetBits p.2 (edgeBits (cols (V.next s 3)) (V.next p.1 3)))

private theorem laws (V : Table S) (n : Nat) (cols : S→List (S×Nat))
    (good : ∀ s,checkColumn V cols (2^n-1) s=true) (i : Fin n) :
    let z := fun s=>readColumn i.val s (cols s)
    Function.Involutive z ∧ (∀ s,V.tag (z s)=V.tag s) ∧ Commutes V z := by
  have rows (s : S) := good s
  simp only [checkColumn,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at rows
  let z := fun s=>readColumn i.val s (cols s)
  have hit (s : S) : ∃ p∈cols s,p.2.testBit i.val=true := by
    have on : (unionBits ((cols s).map Prod.snd)).testBit i.val=true := by
      rw [(rows s).1.2,Nat.testBit_two_pow_sub_one]; exact decide_eq_true i.isLt
    obtain ⟨_,mem,bit⟩ := (bit_union _ _).mp on
    obtain ⟨p,inside,rfl⟩ := List.mem_map.mp mem
    exact ⟨p,inside,bit⟩
  have state (s : S) : z (z s)=s ∧ V.tag (z s)=V.tag s ∧
      (z (V.next s 2)=V.next (z s) 2) ∧ z (V.next s 3)=V.next (z s) 3 := by
    obtain ⟨p,member,bit⟩ := hit s
    have toState : z s=p.1 := read_of_bit _ _ (rows s).1.1 member bit
    have test := (rows s).2 p member
    rw [toState]
    exact ⟨read_edge _ _ _ (rows _).1.1 (subset_bit test.1.1.2 bit),test.1.1.1,
      read_edge _ _ _ (rows _).1.1 (subset_bit test.1.2 bit),
      read_edge _ _ _ (rows _).1.1 (subset_bit test.2 bit)⟩
  refine ⟨fun s=>(state s).1,fun s=>(state s).2.1,?_⟩
  intro s r far
  fin_cases r
  · exact False.elim (far.1 rfl)
  · exact False.elim (far.2 rfl)
  · exact (state s).2.2.1
  · exact (state s).2.2.2

theorem lower_packets {b : Bool} (V : Table S) (base : Valid b V) (fixed : ∀ s,V.next s 0=s)
    (vertices : ∀ z s,Nonempty (Packet b (withZero V z) s 0)) (rings : ∀ s,Nonempty (Packet b (doubled V) (s,false) 1))
    (n : Nat) (cols : S→List (S×Nat)) (good : ∀ s,checkColumn V cols (2^n-1) s=true) (i : Fin n) :
    let z := fun s=>readColumn i.val s (cols s); let Q := withZero V z
    Valid b Q ∧ (∀ s,Nonempty (Packet b Q s 0)) ∧ ∀ s,Nonempty (Packet b Q s 1) := by
  obtain ⟨inv,color,comm⟩ := laws V n cols good i
  exact ⟨valid_completion V base fixed _ inv color,vertices _,
    fun s=>(rings s).map (descend V _ inv color comm)⟩

end SquareHex.MixedMoves.Batch
#print axioms SquareHex.MixedMoves.Batch.lower_packets
