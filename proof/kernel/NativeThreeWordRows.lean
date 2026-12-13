import NativeRootWordBound
import NativeMultipleReaderWords
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Eleven
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
abbrev H := FurtherH11R00.hd
def roots : Finset (Fin 66) := {0,5,7}
def route : Fin 132→List (Fin 3) := (fun a=>(#[[],[2],[1],[1,2],[2,1],[2,1,2],[1,2,1],[1,2,1,2],[2,1,2,1],[1,2,1,2,1],[0],[0,2],[0,1],[0,1,2],[0,2,1],[0,2,1,2],[0,1,2,1],[0,1,2,1,2],[0,2,1,2,1],[0,1,2,1,2,1],[1,0],[1,0,2],[0,1,0],[0,1,0,2],[0,1,0,2,1],[0,1,0,2,1,2],[1,0,2,1],[1,0,2,1,2],[0,1,0,2,1,2,1],[1,0,2,1,2,1],[2,1,0],[2,1,0,2],[0,2,1,0],[0,2,1,0,2],[2,1,0,2,1],[2,1,0,2,1,2],[0,2,1,0,2,1],[0,2,1,0,2,1,2],[2,1,0,2,1,2,1],[2,1,0,2,1,2,1,2],[0,2,1,0,2,1,2,1],[0,2,1,0,2,1,2,1,2],[0,1,2,1,0],[0,1,2,1,0,2],[0,1,0,2,1,0],[0,1,0,2,1,0,2],[0,1,2,1,0,2,1],[0,1,2,1,0,2,1,2],[0,1,0,2,1,0,2,1],[0,1,0,2,1,0,2,1,2],[0,1,2,1,0,2,1,2,1],[0,1,2,1,0,2,1,2,1,2],[0,1,0,2,1,0,2,1,2,1],[0,1,0,2,1,0,2,1,2,1,2],[1,2,1,0],[1,2,1,0,2],[1,0,2,1,0],[1,0,2,1,0,2],[1,2,1,0,2,1],[1,2,1,0,2,1,2],[1,0,2,1,0,2,1],[1,0,2,1,0,2,1,2],[1,0,2,1,0,2,1,2,1],[1,0,2,1,0,2,1,2,1,2],[1,2,1,0,2,1,2,1],[1,2,1,0,2,1,2,1,2],[2,1,2,1,0],[1,2,1,2,1,0],[2,1,0,2,1,0],[2,1,0,2,1,0,2],[1,2,1,0,2,1,0],[1,2,1,0,2,1,0,2],[2,1,0,2,1,0,2,1],[2,1,0,2,1,0,2,1,2],[1,2,1,0,2,1,0,2,1],[1,2,1,0,2,1,0,2,1,2],[2,1,0,2,1,0,2,1,2,1],[1,2,1,0,2,1,0,2,1,2,1],[0,2,1,2,1,0],[0,1,2,1,2,1,0],[0,2,1,0,2,1,0],[0,2,1,0,2,1,0,2],[0,1,2,1,0,2,1,0],[0,1,2,1,0,2,1,0,2],[0,2,1,0,2,1,0,2,1],[0,2,1,0,2,1,0,2,1,2],[0,1,2,1,0,2,1,0,2,1],[0,1,2,1,0,2,1,0,2,1,2],[0,2,1,0,2,1,0,2,1,2,1],[0,1,2,1,0,2,1,0,2,1,2,1],[0,1,0,2,1,2,1,0],[1,0,2,1,2,1,0],[0,1,0,2,1,0,2,1,0],[0,1,0,2,1,0,2,1,0,2],[1,0,2,1,0,2,1,0],[1,0,2,1,0,2,1,0,2],[0,1,0,2,1,0,2,1,0,2,1],[0,1,0,2,1,0,2,1,0,2,1,2],[1,0,2,1,0,2,1,0,2,1],[1,0,2,1,0,2,1,0,2,1,2],[0,1,0,2,1,0,2,1,0,2,1,2,1],[1,0,2,1,0,2,1,0,2,1,2,1],[2,1,0,2,1,2,1,0],[2,1,0,2,1,2,1,0,2],[2,1,0,2,1,0,2,1,0],[2,1,0,2,1,0,2,1,0,2],[2,1,0,2,1,2,1,0,2,1],[0,2,1,0,2,1,2,1,0],[0,2,1,0,2,1,2,1,0,2],[0,2,1,0,2,1,0,2,1,0],[0,2,1,0,2,1,0,2,1,0,2],[0,2,1,0,2,1,2,1,0,2,1],[0,1,2,1,0,2,1,2,1,0],[0,1,2,1,0,2,1,2,1,0,2],[0,1,2,1,0,2,1,0,2,1,0],[0,1,2,1,0,2,1,0,2,1,0,2],[0,1,2,1,0,2,1,2,1,0,2,1],[0,1,0,2,1,0,2,1,2,1,0],[0,1,0,2,1,0,2,1,2,1,0,2],[0,1,0,2,1,0,2,1,0,2,1,0],[0,1,0,2,1,0,2,1,0,2,1,0,2],[0,1,0,2,1,0,2,1,2,1,0,2,1],[1,0,2,1,0,2,1,2,1,0],[1,0,2,1,0,2,1,2,1,0,2],[1,0,2,1,0,2,1,0,2,1,0],[1,0,2,1,0,2,1,0,2,1,0,2],[1,0,2,1,0,2,1,2,1,0,2,1],[1,2,1,0,2,1,2,1,0],[1,2,1,0,2,1,2,1,0,2],[1,2,1,0,2,1,0,2,1,0],[1,2,1,0,2,1,0,2,1,0,2],[1,2,1,0,2,1,2,1,0,2,1]])[a.val]!)
private theorem connected : ∀ a,walk (H.source id) 0 (route a)=a := by decide +kernel
def tests : Fin 2→List Test := ![[.meet [2,1,0,2,1,0,2,1,0,2,1] [2,1,0,2,1,0,2,1,0,2],.color [2,1,2] 3],[.meet [2,1,0,2,1,0,2,1,0,2,1] [2,1,0,2,1,0,2,1,0,2],.color [2,1,2] 3]]
private theorem source_passes : ∀ k,(tests k).all (Test.run (H.source id) 0)=true := by decide +kernel
private theorem only : ∀ (k : Fin 2) b,(tests k).all (Test.run (fastRef k) b)=true → b∈roots := by decide +kernel
theorem at_most_three (z : Fin 132→Fin 132) (k : Fin 2) :
    (allowedWords (H.source z) (table k) (mark k)).card ≤ 3 := by
  have images (w) (R : Reader (H.source z) (table k) (Canonical.ConvexRegions.EndpointMarks.erased (H.source z) w) (mark k)) : R.read 0∈roots := by
    have hr : Retains (H.source id) (fastRef k) R.read := by
      rw [←fastRef_eq];refine ⟨fun a=>congrArg Prod.fst (R.obs a),fun a r=>?_⟩
      fin_cases r
      · exact R.step a 1
      · exact R.step a 2
      · exact R.step a 3
    exact only k _ (List.all_eq_true.mpr (fun q h=>q.forward hr 0 (List.all_eq_true.mp (source_passes k) q h)))
  exact (root_word_bound (mark k) 0 (fun a=>⟨_,(H.walk_full z 0 (route a)).trans (connected a)⟩) roots images).trans_eq (by decide +kernel)
theorem words_11 : allowedWords FurtherH11R00.r11w8388608.source (table 0) (mark 0)={8388608,33554432,67108864} := by
  symm;apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact candidate_allowed FurtherH11R00.r11w8388608 FurtherH11R00.r11w8388608_ok (by decide +kernel)
    · exact candidate_allowed FurtherH11R05.r11w33554432 FurtherH11R05.r11w33554432_ok (by decide +kernel)
    · exact candidate_allowed FurtherH11R07.r11w67108864 FurtherH11R07.r11w67108864_ok (by decide +kernel)
  · have cap : (allowedWords FurtherH11R00.r11w8388608.source (table 0) (mark 0)).card ≤ 3 := at_most_three _ 0
    exact cap.trans_eq (by decide +kernel : 3=({8388608,33554432,67108864} : Finset Nat).card)
theorem words_37 : allowedWords FurtherH11R00.r37w16.source (table 1) (mark 1)={16,128,256} := by
  symm;apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact candidate_allowed FurtherH11R00.r37w16 FurtherH11R00.r37w16_ok (by decide +kernel)
    · exact candidate_allowed FurtherH11R05.r37w128 FurtherH11R05.r37w128_ok (by decide +kernel)
    · exact candidate_allowed FurtherH11R07.r37w256 FurtherH11R07.r37w256_ok (by decide +kernel)
  · have cap : (allowedWords FurtherH11R00.r37w16.source (table 1) (mark 1)).card ≤ 3 := at_most_three _ 1
    exact cap.trans_eq (by decide +kernel : 3=({16,128,256} : Finset Nat).card)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Eleven
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Eleven.at_most_three
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Eleven.words_11
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Eleven.words_37
