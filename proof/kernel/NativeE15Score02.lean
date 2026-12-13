import NativeE15Scores
import NativeE15Slices
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem part0 : (slice 0).all (fun (a : S)=>(ids (block a)).all (fun o=> !(good 2 0 o) || edge 2 0 a o))=true := by decide +kernel
private theorem part1 : (slice 1).all (fun (a : S)=>(ids (block a)).all (fun o=> !(good 2 0 o) || edge 2 0 a o))=true := by decide +kernel
private theorem part2 : (slice 2).all (fun (a : S)=>(ids (block a)).all (fun o=> !(good 2 0 o) || edge 2 0 a o))=true := by decide +kernel
private theorem part3 : (slice 3).all (fun (a : S)=>(ids (block a)).all (fun o=> !(good 2 0 o) || edge 2 0 a o))=true := by decide +kernel
private theorem part4 : (slice 4).all (fun (a : S)=>(ids (block a)).all (fun o=> !(good 2 0 o) || edge 2 0 a o))=true := by decide +kernel
private theorem part5 : (slice 5).all (fun (a : S)=>(ids (block a)).all (fun o=> !(good 2 0 o) || edge 2 0 a o))=true := by decide +kernel
theorem cert02 : localOK 2 0=true ∧ witnessOK 2 0=true := ⟨from_slices part0 part1 part2 part3 part4 part5,by decide +kernel⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
