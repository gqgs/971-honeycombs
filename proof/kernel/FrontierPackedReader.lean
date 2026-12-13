import FrontierPaletteLaw
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Canonical Internal
namespace Packed
/-- Seven-bit fields suffice for the 88 flag states and the 85 material states. -/
def digit (z i : Nat) := (z >>> (7*i)) % 128
structure Codes where
  tags : Nat
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat

def Codes.column (c : Codes) (r : I4) := ![c.r0,c.r1,c.r2,c.r3] r

def Codes.table (c : Codes) (n : Nat) [NeZero n] : Table (Fin n) where
  tag a := ⟨digit c.tags a.val % 4,Nat.mod_lt _ (by decide)⟩
  next a r := ⟨digit (c.column r) a.val % n,Nat.mod_lt _ (NeZero.pos n)⟩

def entry (z i : Nat) := digit z i % 85
def move (z i : Nat) := digit z i % 88
def read (z : Nat) (a : Fin 88) : Fin 85 := ⟨entry z a.val,Nat.mod_lt _ (by decide)⟩

def edge (src dst z i : Nat) : Bool :=
  entry z (move src i) == digit dst (entry z i) % 85

def checkAt (s v : Codes) (bits facet word z i : Nat) : Bool :=
  (digit s.tags i % 4 == digit v.tags (entry z i) % 4) &&
  ((word.testBit (digit facet i)) == bits.testBit (entry z i)) &&
  edge s.r0 v.r0 z i && edge s.r1 v.r1 z i && edge s.r2 v.r2 z i &&
  (!(word.testBit (digit facet i)) || edge s.r3 v.r3 z i)

def allBelow (p : Nat→Bool) : Nat→Bool
  | 0=>true
  | n+1=>p n && allBelow p n

private theorem allBelow_spec {p : Nat→Bool} {n : Nat} (h : allBelow p n=true)
    {i : Nat} (hi : i<n) : p i=true := by
  induction n with
  | zero=>omega
  | succ n ih=>
    have hp : p n=true ∧ allBelow p n=true := by simpa only [allBelow,Bool.and_eq_true] using h
    by_cases e : i=n
    · exact e ▸ hp.1
    · exact ih hp.2 (by omega)

def checked (s v : Codes) (bits facet word z : Nat)
    (h : allBelow (checkAt s v bits facet word z) 88=true) :
    InternalMap (s.table 88) (v.table 85) (fun a=>word.testBit (digit facet a.val)) (fun c=>bits.testBit c.val) := by
  have fields (a : Fin 88) := allBelow_spec h a.isLt
  simp only [checkAt,Bool.and_eq_true,beq_iff_eq] at fields
  refine ⟨read z,?_,?_,?_⟩
  · intro a;apply Fin.ext;exact (fields a).1.1.1.1.1
  · intro a;exact (fields a).1.1.1.1.2
  · intro a r allowed;apply Fin.ext
    have x:=fields a
    fin_cases r
    · exact beq_iff_eq.mp x.1.1.1.2
    · exact beq_iff_eq.mp x.1.1.2
    · exact beq_iff_eq.mp x.1.2
    · have on : word.testBit (digit facet a.val)=true := allowed.resolve_left (fun h=>h rfl)
      have last:=x.2
      rw [on] at last
      exact beq_iff_eq.mp last
end Packed
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Packed.checked
