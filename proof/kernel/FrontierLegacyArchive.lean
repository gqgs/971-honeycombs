import FrontierLegacy00
import FrontierLegacy01
import FrontierLegacy02
import FrontierLegacy03
import FrontierLegacy04
import FrontierLegacy05
import FrontierLegacy06
import FrontierLegacy07
import FrontierLegacy08
import FrontierLegacy09
import FrontierLegacy10
import FrontierLegacy11
import FrontierLegacy12
import FrontierLegacy13
import FrontierLegacy14
import FrontierLegacy15
import FrontierLegacy16
import FrontierLegacy17
import FrontierLegacy18
import FrontierLegacy19
import FrontierLegacy20
import FrontierLegacy21
import FrontierLegacy22
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
abbrev OldIndex := Fin 23
def oldCode (i : OldIndex) : Code := i.castLE (by decide)
def oldNumber : Small.Key→OldIndex := Sum.elim (Sum.elim (Sum.elim (fun i=>(#[0,1,2,3])[i.val]!) (fun i=>(#[19,20,21,22])[i.val]!)) (fun i=>(#[12,18])[i.val]!)) (fun i=>(#[4,5,6,7,8,9,10,11,13,14,15,16,17])[i.val]!)
def oldRef : OldIndex→Small.Reference := ![L00.reference,L01.reference,L02.reference,L03.reference,L04.reference,L05.reference,L06.reference,L07.reference,L08.reference,L09.reference,L10.reference,L11.reference,L12.reference,L13.reference,L14.reference,L15.reference,L16.reference,L17.reference,L18.reference,L19.reference,L20.reference,L21.reference,L22.reference]
theorem ref_number (i : OldIndex) : oldNumber (Small.refKey (oldRef i))=i := by fin_cases i <;> decide +kernel
theorem number_ref (i : Small.Key) : Small.refKey (oldRef (oldNumber i))=i := by
  rcases i with ((i|i)|i)|i <;> fin_cases i <;> decide +kernel
def oldView : (i : OldIndex)→LegacyView (Small.refBody (oldRef i)) (oldCode i) :=
  Fin.cases L00.view (Fin.cases L01.view (Fin.cases L02.view (Fin.cases L03.view (Fin.cases L04.view (Fin.cases L05.view (Fin.cases L06.view (Fin.cases L07.view (Fin.cases L08.view (Fin.cases L09.view (Fin.cases L10.view (Fin.cases L11.view (Fin.cases L12.view (Fin.cases L13.view (Fin.cases L14.view (Fin.cases L15.view (Fin.cases L16.view (Fin.cases L17.view (Fin.cases L18.view (Fin.cases L19.view (Fin.cases L20.view (Fin.cases L21.view (Fin.cases L22.view (fun i=>Fin.elim0 i)))))))))))))))))))))))
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.ref_number
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.number_ref
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.oldView
