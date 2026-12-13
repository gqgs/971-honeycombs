import NativeE15HeaderData
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem shared1 : (hd 1).Shared := by
  intro k a
  fin_cases k
  · have h : (List.finRange 264).all (fun x=>decide ((hd 1).tag x=(fastRef 0).tag ((hd 1).read x) ∧ (hd 1).marked 0 x=fastMarks 0 ((hd 1).read x) ∧ (hd 1).zeroImage 0 x=(fastRef 0).next ((hd 1).read x) 0 ∧ (hd 1).read ((hd 1).m1 x)=(fastRef 0).next ((hd 1).read x) 1 ∧ (hd 1).read ((hd 1).m2 x)=(fastRef 0).next ((hd 1).read x) 2 ∧ (hd 1).read ((hd 1).m3 x)=(fastRef 0).next ((hd 1).read x) 3 ∧ (hd 1).m1 ((hd 1).m1 x)=x ∧ (hd 1).m2 ((hd 1).m2 x)=x ∧ (hd 1).m3 ((hd 1).m3 x)=x))=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h a (List.mem_finRange _))
  · have h : (List.finRange 264).all (fun x=>decide ((hd 1).tag x=(fastRef 1).tag ((hd 1).read x) ∧ (hd 1).marked 1 x=fastMarks 1 ((hd 1).read x) ∧ (hd 1).zeroImage 1 x=(fastRef 1).next ((hd 1).read x) 0 ∧ (hd 1).read ((hd 1).m1 x)=(fastRef 1).next ((hd 1).read x) 1 ∧ (hd 1).read ((hd 1).m2 x)=(fastRef 1).next ((hd 1).read x) 2 ∧ (hd 1).read ((hd 1).m3 x)=(fastRef 1).next ((hd 1).read x) 3 ∧ (hd 1).m1 ((hd 1).m1 x)=x ∧ (hd 1).m2 ((hd 1).m2 x)=x ∧ (hd 1).m3 ((hd 1).m3 x)=x))=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h a (List.mem_finRange _))
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
