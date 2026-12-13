import MixedCornerActions

/-! A rank-zero choice in an archived endpoint register cannot alter its
rank-zero-deleted local chart. The chosen crossing need not be fixed or
known in order to construct this packet. -/
namespace SquareHex.MixedMoves.VertexCompletions
open Template KleinFans
noncomputable section
variable {S : Type*} {b : Bool} {V : Table S} {s : S}

def withZero (V : Table S) (choose : S→S) : Table S where
  tag := V.tag
  next t r := if r=0 then choose t else V.next t r

def transfer (Q : Packet b V s 0) (choose : S→S) : Packet b (withZero V choose) s 0 :=
  Q.map id (fun _=>rfl) (by intro t r ne; simp [withZero,ne])

theorem transfer_image (Q : Packet b V s 0) (choose : S→S) :
    (transfer Q choose).image=Q.image := rfl

end
end SquareHex.MixedMoves.VertexCompletions
#print axioms SquareHex.MixedMoves.VertexCompletions.transfer
