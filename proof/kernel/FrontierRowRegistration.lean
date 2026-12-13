import FrontierPaletteLaw
import MixedBatch73M0S07
import SmallPhysicalCensus
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud SquareHex.KleinNearest
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
abbrev RowId := Fin 89
abbrev State := Fin 88
abbrev archived (j : RowId) := MixedBatch73M0S07Cols.rows j
abbrev valid (j : RowId) := (MixedBatch73M0S07Cols.firstRanks j).1
abbrev literalMask (j : RowId) (w : Nat) := ConvexRegions.EndpointMarks.erased (archived j) w
abbrev family (j : RowId) (w : Nat) := groupFamily (archived j) 0 (valid j) (literalMask j w)
abbrev Realized (j : RowId) (w : Nat) := Evidence (archived j) 0 (valid j) (literalMask j w)

def guard (a : State) := (193428131138340667952988165:Nat).testBit a.val=true
instance (a : State) : Decidable (guard a) := by unfold guard;infer_instance

theorem exact_realization {j : RowId} {T : Table State} (same : archived j=T)
    {w : Nat} {m : State→Bool} (raw : ConvexRegions.EndpointMarks.erased T w=m)
    (f : InternalMap T Palette.T m Palette.mask) (sym : erasedSymmetric (V:=T) m)
    (clear : ∀ a,guard a → m a=false) (stay : ∀ a r,guard a → r≠3 → guard (T.next a r))
    (paths : ∀ a,∃ p,PathVertices.walkAway T a p=0) : Realized j w := by
  subst T;subst m
  let pk:=MixedBatch73M0S07.packets j
  refine (Palette.law.certify f pk sym ?_ 0 paths).toEvidence
  intro z hz
  apply seed_of_intact pk guard _ stay ((registered true (archived j) 0 (valid j)).rootLabel) (by decide +kernel : guard 0)
  intro a ha
  have off:=clear a ha
  cases e : z a with
  | false => rfl
  | true => exact Bool.noConfusion ((hz a e).symm.trans off)

structure RowData (j : RowId) where
  size : Nat
  word : Fin size→Nat
  distinct : Function.Injective word
  geometry : ∀ i,Realized j (word i)

theorem Realized.physical_family {j : RowId} {w : Nat} (h : Realized j w) : Small.Physical (family j w) :=
  ⟨_,_,h.physical,literal_family.symm⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.exact_realization
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Realized.physical_family
