import FrontierPackedReader
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight
open Canonical Internal
open private allBelow_spec from FrontierPackedReader
namespace Fields
def digit (width z i : Nat) := (z >>> (width*i)) % 2^width
structure TableCode where
  width : Nat
  tags : Nat
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
def TableCode.col (c : TableCode) (r : I4) := ![c.r0,c.r1,c.r2,c.r3] r
def TableCode.table (c : TableCode) (n : Nat) [NeZero n] : Table (Fin n) where
  tag a := ⟨digit c.width c.tags a.val % 4,Nat.mod_lt _ (by decide)⟩
  next a r := ⟨digit c.width (c.col r) a.val % n,Nat.mod_lt _ (NeZero.pos n)⟩
def allowed (s v : TableCode) (n k on bits mapping a : Nat) : Bool :=
  let read b:=digit v.width mapping b % k
  let edge x y:=read (digit s.width x a % n)==digit v.width y (read a) % k
  (digit s.width s.tags a % 4==digit v.width v.tags (read a) % 4) &&
  (on.testBit a==bits.testBit (read a)) &&
  edge s.r0 v.r0 && edge s.r1 v.r1 && edge s.r2 v.r2 &&
  (!(on.testBit a) || edge s.r3 v.r3)
def marks (z : Nat) {n : Nat} (a : Fin n) := z.testBit a.val
def internalMap (s v : TableCode) (n k : Nat) [NeZero n] [NeZero k] (on bits mapping : Nat)
    (h : Packed.allBelow (allowed s v n k on bits mapping) n=true) :
    InternalMap (s.table n) (v.table k) (marks on) (marks bits) := by
  let f (a : Fin n) : Fin k := ⟨digit v.width mapping a.val % k,Nat.mod_lt _ (NeZero.pos k)⟩
  have cert (a : Fin n):=allBelow_spec h a.isLt
  simp only [allowed,Bool.and_eq_true] at cert
  refine ⟨f,?_,?_,?_⟩
  · intro a;exact Fin.ext (beq_iff_eq.mp (cert a).1.1.1.1.1)
  · intro a;exact beq_iff_eq.mp (cert a).1.1.1.1.2
  · intro a r hr;apply Fin.ext;fin_cases r
    · exact beq_iff_eq.mp (cert a).1.1.1.2
    · exact beq_iff_eq.mp (cert a).1.1.2
    · exact beq_iff_eq.mp (cert a).1.2
    · have em : on.testBit a.val=true:=hr.resolve_left (fun p=>p rfl)
      have endStep:=(cert a).2;rw [em] at endStep;exact beq_iff_eq.mp endStep
end Fields
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Fields.internalMap
