import FrontierLanguageTables
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Canonical PairSearch Internal
noncomputable section
structure RowCoding (j : RowId) (d : RowData j) where
  key : Fin d.size→Code
  decoder : ∀ i,Reader (archived j) (language (key i)).T (literalMask j (d.word i)) (language (key i)).mask
  connected : Connected (archived j)

def original_reader {j : RowId} {T : Table State} (same : archived j=T)
    {w : Nat} {m : State→Bool} (raw : ConvexRegions.EndpointMarks.erased T w=m)
    {U : Type} {V : Table U} {n : U→Bool} (R : Reader T V m n) : Reader (archived j) V (literalMask j w) n := by
  subst T;subst m;exact R
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
