import TwinSharedOld0
import TwinSharedOld1
import TwinSharedOld2
import TwinSharedOld3
import TwinSharedOld4
import TwinSharedOld5
import TwinSharedOld6
import TwinSharedOld7
import TwinSharedOld8
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def readOld : (j : Fin 9)→Reader R137.archived (language (oldCode (oldIndex j))).T (R137.literalMask (R137.word (repIndex (shared j)))) (language (oldCode (oldIndex j))).mask :=
  Fin.cases Old0.reader (Fin.cases Old1.reader (Fin.cases Old2.reader (Fin.cases Old3.reader (Fin.cases Old4.reader (Fin.cases Old5.reader (Fin.cases Old6.reader (Fin.cases Old7.reader (Fin.cases Old8.reader (fun j=>Fin.elim0 j)))))))))
theorem shared_old (j : Fin 9) : ProperMaps (bodies (rep (shared j))) (Small.refBody (oldRef (oldIndex j))) := by
  have small : (shared j).val<423 := (by decide +kernel : ∀ i,(shared i).val<423) j
  rw [rep,if_pos small];apply R137.achiral
  let d:=oldView (oldIndex j);rw [d.physicalEq]
  exact readers_transport (readOld j) d.decoder 0 d.root R137.valid d.ok d.connected (reader_onto d.decoder d.root (language_connected _))
theorem past_bound (i : OldIndex) : (oldView i).size<132 := (by decide +kernel : ∀ j : OldIndex,(oldView j).size<132) i
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.shared_old
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.past_bound
