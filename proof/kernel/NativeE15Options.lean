import NativeE15Slices
import NativeE15OptionPart0
import NativeE15OptionPart1
import NativeE15OptionPart2
import NativeE15OptionPart3
import NativeE15OptionPart4
import NativeE15OptionPart5

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open SquareHex.ReaderMasks
noncomputable section
set_option maxRecDepth 160000
set_option exponentiation.threshold 60000
set_option maxHeartbeats 0

def active (j : J) (o : O) := (bits o).testBit j.val
theorem cover (b : Fin 24) : GoodBlock b := by
  fin_cases b
  exact block0
  exact block1
  exact block2
  exact block3
  exact block4
  exact block5
  exact block6
  exact block7
  exact block8
  exact block9
  exact block10
  exact block11
  exact block12
  exact block13
  exact block14
  exact block15
  exact block16
  exact block17
  exact block18
  exact block19
  exact block20
  exact block21
  exact block22
  exact block23
theorem one_option (j : J) (a : S) : ∃! o,o∈ids (block a) ∧ active j o=true :=
  exactly_one (bits:=bits) (xs:=ids (block a)) (n:=53373) (cover (block a)).1 (cover (block a)).2 j

def opt (j : J) (a : S) : O := (one_option j a).exists.choose
theorem picked (j : J) (a : S) : opt j a∈ids (block a) ∧ active j (opt j a)=true :=
  (one_option j a).exists.choose_spec

theorem opt_eq {j : J} {a : S} {o : O} (inc : o∈ids (block a)) (on : active j o=true) : opt j a=o :=
  (one_option j a).unique (picked j a) ⟨inc,on⟩

def z (j : J) (a : S) := dst (opt j a) a

theorem reciprocal (a : S) : (ids (block a)).all (reverseOK a)=true := by
  exact List.all_eq_true.mp (from_slices back0 back1 back2 back3 back4 back5) a (List.mem_finRange _)

theorem z_involution (j : J) (a : S) : z j (z j a)=a := by
  let o:=opt j a
  have h : o∈ids (block (dst o a)) ∧ dst o (dst o a)=a := by
    simpa [reverseOK] using List.all_eq_true.mp (reciprocal a) o (picked j a).1
  change dst (opt j (dst o a)) (dst o a)=a
  rw [opt_eq h.1 (picked j a).2];exact h.2
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15.cover
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15.z_involution
