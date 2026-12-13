import NativeLiftH09Complete
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H09
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem inv0 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column0 j (column0 j a)=a))=true := by decide +kernel
private theorem inv1 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column1 j (column1 j a)=a))=true := by decide +kernel
private theorem inv2 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column2 j (column2 j a)=a))=true := by decide +kernel
private theorem inv3 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column3 j (column3 j a)=a))=true := by decide +kernel
private theorem inv4 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column4 j (column4 j a)=a))=true := by decide +kernel
private theorem inv5 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column5 j (column5 j a)=a))=true := by decide +kernel
private theorem inv6 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column6 j (column6 j a)=a))=true := by decide +kernel
private theorem inv7 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column7 j (column7 j a)=a))=true := by decide +kernel
private theorem inv8 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column8 j (column8 j a)=a))=true := by decide +kernel
private theorem inv9 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column9 j (column9 j a)=a))=true := by decide +kernel
private theorem inv10 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column10 j (column10 j a)=a))=true := by decide +kernel
private theorem inv11 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column11 j (column11 j a)=a))=true := by decide +kernel
private theorem inv12 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column12 j (column12 j a)=a))=true := by decide +kernel
private theorem inv13 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column13 j (column13 j a)=a))=true := by decide +kernel
private theorem inv14 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column14 j (column14 j a)=a))=true := by decide +kernel
private theorem inv15 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column15 j (column15 j a)=a))=true := by decide +kernel
private theorem inv16 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column16 j (column16 j a)=a))=true := by decide +kernel
private theorem inv17 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column17 j (column17 j a)=a))=true := by decide +kernel
private theorem inv18 : ∀ j : Fin 10,(List.finRange 132).all (fun a=>decide (column18 j (column18 j a)=a))=true := by decide +kernel
theorem column_inverse (j : Fin 190) (a : Fin 132) : column j (column j a)=a := by
  have all (b : Fin 19) (i : Fin 10) : (List.finRange 132).all (fun x=>decide (zblock b i (zblock b i x)=x))=true := by
    fin_cases b
    · exact inv0 i
    · exact inv1 i
    · exact inv2 i
    · exact inv3 i
    · exact inv4 i
    · exact inv5 i
    · exact inv6 i
    · exact inv7 i
    · exact inv8 i
    · exact inv9 i
    · exact inv10 i
    · exact inv11 i
    · exact inv12 i
    · exact inv13 i
    · exact inv14 i
    · exact inv15 i
    · exact inv16 i
    · exact inv17 i
    · exact inv18 i
  exact of_decide_eq_true (List.all_eq_true.mp (all ⟨j.val/10,by omega⟩ ⟨j.val%10,by omega⟩) a (List.mem_finRange _))
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H09
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H09.column_inverse
