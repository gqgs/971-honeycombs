import MixedBatch73M0S02R2P0000
import MixedBatch73M0S02R2P0001
import MixedBatch73M0S02R2P0002
namespace SquareHex.MixedMoves.MixedBatch73M0S02R2
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def slots0 : List (Entry 8 MixedBatch73M0S02Cols.rows 0 2 true) := [MixedBatch73M0S02R2P0000.slot0 0 0 rfl,MixedBatch73M0S02R2P0000.slot1 0 0 rfl]
private theorem full0 : unionBits (slots0.map Entry.mask)=2^8-1 := by decide
private def slots1 : List (Entry 8 MixedBatch73M0S02Cols.rows 1 2 true) := [MixedBatch73M0S02R2P0000.slot0 1 3 rfl,MixedBatch73M0S02R2P0000.slot1 1 3 rfl]
private theorem full1 : unionBits (slots1.map Entry.mask)=2^8-1 := by decide
private def slots2 : List (Entry 8 MixedBatch73M0S02Cols.rows 2 2 true) := [MixedBatch73M0S02R2P0000.slot0 2 2 rfl,MixedBatch73M0S02R2P0000.slot1 2 1 rfl]
private theorem full2 : unionBits (slots2.map Entry.mask)=2^8-1 := by decide
private def slots3 : List (Entry 8 MixedBatch73M0S02Cols.rows 3 2 true) := [MixedBatch73M0S02R2P0000.slot0 3 7 rfl,MixedBatch73M0S02R2P0000.slot1 3 5 rfl]
private theorem full3 : unionBits (slots3.map Entry.mask)=2^8-1 := by decide
private def slots4 : List (Entry 8 MixedBatch73M0S02Cols.rows 4 2 true) := [MixedBatch73M0S02R2P0000.slot2 4 2 rfl,MixedBatch73M0S02R2P0000.slot3 4 2 rfl,MixedBatch73M0S02R2P0000.slot4 4 2 rfl,MixedBatch73M0S02R2P0000.slot5 4 2 rfl]
private theorem full4 : unionBits (slots4.map Entry.mask)=2^8-1 := by decide
private def slots5 : List (Entry 8 MixedBatch73M0S02Cols.rows 5 2 true) := [MixedBatch73M0S02R2P0000.slot2 5 7 rfl,MixedBatch73M0S02R2P0000.slot3 5 7 rfl,MixedBatch73M0S02R2P0000.slot4 5 7 rfl,MixedBatch73M0S02R2P0000.slot5 5 7 rfl]
private theorem full5 : unionBits (slots5.map Entry.mask)=2^8-1 := by decide
private def slots6 : List (Entry 8 MixedBatch73M0S02Cols.rows 6 2 true) := [MixedBatch73M0S02R2P0000.slot3 6 4 rfl,MixedBatch73M0S02R2P0000.slot4 6 6 rfl,MixedBatch73M0S02R2P0000.slot5 6 4 rfl,MixedBatch73M0S02R2P0000.slot6 6 2 rfl]
private theorem full6 : unionBits (slots6.map Entry.mask)=2^8-1 := by decide
private def slots7 : List (Entry 8 MixedBatch73M0S02Cols.rows 7 2 true) := [MixedBatch73M0S02R2P0000.slot3 7 9 rfl,MixedBatch73M0S02R2P0000.slot4 7 11 rfl,MixedBatch73M0S02R2P0000.slot5 7 9 rfl,MixedBatch73M0S02R2P0000.slot6 7 7 rfl]
private theorem full7 : unionBits (slots7.map Entry.mask)=2^8-1 := by decide
private def slots8 : List (Entry 8 MixedBatch73M0S02Cols.rows 8 2 true) := [MixedBatch73M0S02R2P0000.slot7 8 2 rfl,MixedBatch73M0S02R2P0000.slot8 8 2 rfl,MixedBatch73M0S02R2P0000.slot9 8 2 rfl,MixedBatch73M0S02R2P0000.slot10 8 2 rfl]
private theorem full8 : unionBits (slots8.map Entry.mask)=2^8-1 := by decide
private def slots9 : List (Entry 8 MixedBatch73M0S02Cols.rows 9 2 true) := [MixedBatch73M0S02R2P0000.slot7 9 7 rfl,MixedBatch73M0S02R2P0000.slot8 9 4 rfl,MixedBatch73M0S02R2P0000.slot9 9 6 rfl,MixedBatch73M0S02R2P0000.slot10 9 4 rfl]
private theorem full9 : unionBits (slots9.map Entry.mask)=2^8-1 := by decide
private def slots10 : List (Entry 8 MixedBatch73M0S02Cols.rows 10 2 true) := [MixedBatch73M0S02R2P0000.slot2 10 0 rfl,MixedBatch73M0S02R2P0000.slot3 10 0 rfl,MixedBatch73M0S02R2P0000.slot4 10 0 rfl,MixedBatch73M0S02R2P0000.slot5 10 0 rfl]
private theorem full10 : unionBits (slots10.map Entry.mask)=2^8-1 := by decide
private def slots11 : List (Entry 8 MixedBatch73M0S02Cols.rows 11 2 true) := [MixedBatch73M0S02R2P0000.slot2 11 3 rfl,MixedBatch73M0S02R2P0000.slot3 11 3 rfl,MixedBatch73M0S02R2P0000.slot4 11 3 rfl,MixedBatch73M0S02R2P0000.slot5 11 3 rfl]
private theorem full11 : unionBits (slots11.map Entry.mask)=2^8-1 := by decide
private def slots12 : List (Entry 8 MixedBatch73M0S02Cols.rows 12 2 true) := [MixedBatch73M0S02R2P0000.slot3 12 1 rfl,MixedBatch73M0S02R2P0000.slot4 12 10 rfl,MixedBatch73M0S02R2P0000.slot5 12 1 rfl,MixedBatch73M0S02R2P0000.slot6 12 0 rfl]
private theorem full12 : unionBits (slots12.map Entry.mask)=2^8-1 := by decide
private def slots13 : List (Entry 8 MixedBatch73M0S02Cols.rows 13 2 true) := [MixedBatch73M0S02R2P0000.slot3 13 5 rfl,MixedBatch73M0S02R2P0000.slot4 13 14 rfl,MixedBatch73M0S02R2P0000.slot5 13 5 rfl,MixedBatch73M0S02R2P0000.slot6 13 3 rfl]
private theorem full13 : unionBits (slots13.map Entry.mask)=2^8-1 := by decide
private def slots14 : List (Entry 8 MixedBatch73M0S02Cols.rows 14 2 true) := [MixedBatch73M0S02R2P0000.slot11 14 0 rfl,MixedBatch73M0S02R2P0001.slot0 14 0 rfl]
private theorem full14 : unionBits (slots14.map Entry.mask)=2^8-1 := by decide
private def slots15 : List (Entry 8 MixedBatch73M0S02Cols.rows 15 2 true) := [MixedBatch73M0S02R2P0000.slot11 15 3 rfl,MixedBatch73M0S02R2P0001.slot0 15 3 rfl]
private theorem full15 : unionBits (slots15.map Entry.mask)=2^8-1 := by decide
private def slots16 : List (Entry 8 MixedBatch73M0S02Cols.rows 16 2 true) := [MixedBatch73M0S02R2P0001.slot0 16 1 rfl,MixedBatch73M0S02R2P0001.slot1 16 0 rfl]
private theorem full16 : unionBits (slots16.map Entry.mask)=2^8-1 := by decide
private def slots17 : List (Entry 8 MixedBatch73M0S02Cols.rows 17 2 true) := [MixedBatch73M0S02R2P0001.slot0 17 5 rfl,MixedBatch73M0S02R2P0001.slot1 17 3 rfl]
private theorem full17 : unionBits (slots17.map Entry.mask)=2^8-1 := by decide
private def slots18 : List (Entry 8 MixedBatch73M0S02Cols.rows 18 2 true) := [MixedBatch73M0S02R2P0001.slot2 18 3 rfl,MixedBatch73M0S02R2P0001.slot3 18 3 rfl,MixedBatch73M0S02R2P0001.slot4 18 3 rfl,MixedBatch73M0S02R2P0001.slot5 18 3 rfl]
private theorem full18 : unionBits (slots18.map Entry.mask)=2^8-1 := by decide
private def slots19 : List (Entry 8 MixedBatch73M0S02Cols.rows 19 2 true) := [MixedBatch73M0S02R2P0001.slot2 19 0 rfl,MixedBatch73M0S02R2P0001.slot3 19 0 rfl,MixedBatch73M0S02R2P0001.slot4 19 0 rfl,MixedBatch73M0S02R2P0001.slot5 19 0 rfl]
private theorem full19 : unionBits (slots19.map Entry.mask)=2^8-1 := by decide
private def slots20 : List (Entry 8 MixedBatch73M0S02Cols.rows 20 2 true) := [MixedBatch73M0S02R2P0001.slot3 20 14 rfl,MixedBatch73M0S02R2P0001.slot4 20 5 rfl,MixedBatch73M0S02R2P0001.slot5 20 5 rfl,MixedBatch73M0S02R2P0001.slot6 20 3 rfl]
private theorem full20 : unionBits (slots20.map Entry.mask)=2^8-1 := by decide
private def slots21 : List (Entry 8 MixedBatch73M0S02Cols.rows 21 2 true) := [MixedBatch73M0S02R2P0001.slot3 21 10 rfl,MixedBatch73M0S02R2P0001.slot4 21 1 rfl,MixedBatch73M0S02R2P0001.slot5 21 1 rfl,MixedBatch73M0S02R2P0001.slot6 21 0 rfl]
private theorem full21 : unionBits (slots21.map Entry.mask)=2^8-1 := by decide
private def slots22 : List (Entry 8 MixedBatch73M0S02Cols.rows 22 2 true) := [MixedBatch73M0S02R2P0000.slot7 22 0 rfl,MixedBatch73M0S02R2P0000.slot8 22 0 rfl,MixedBatch73M0S02R2P0000.slot9 22 0 rfl,MixedBatch73M0S02R2P0000.slot10 22 0 rfl]
private theorem full22 : unionBits (slots22.map Entry.mask)=2^8-1 := by decide
private def slots23 : List (Entry 8 MixedBatch73M0S02Cols.rows 23 2 true) := [MixedBatch73M0S02R2P0000.slot7 23 3 rfl,MixedBatch73M0S02R2P0000.slot8 23 1 rfl,MixedBatch73M0S02R2P0000.slot9 23 3 rfl,MixedBatch73M0S02R2P0000.slot10 23 1 rfl]
private theorem full23 : unionBits (slots23.map Entry.mask)=2^8-1 := by decide
private def slots24 : List (Entry 8 MixedBatch73M0S02Cols.rows 24 2 true) := [MixedBatch73M0S02R2P0000.slot11 24 2 rfl,MixedBatch73M0S02R2P0001.slot0 24 2 rfl]
private theorem full24 : unionBits (slots24.map Entry.mask)=2^8-1 := by decide
private def slots25 : List (Entry 8 MixedBatch73M0S02Cols.rows 25 2 true) := [MixedBatch73M0S02R2P0000.slot11 25 7 rfl,MixedBatch73M0S02R2P0001.slot0 25 7 rfl]
private theorem full25 : unionBits (slots25.map Entry.mask)=2^8-1 := by decide
private def slots26 : List (Entry 8 MixedBatch73M0S02Cols.rows 26 2 true) := [MixedBatch73M0S02R2P0001.slot0 26 4 rfl,MixedBatch73M0S02R2P0001.slot1 26 2 rfl]
private theorem full26 : unionBits (slots26.map Entry.mask)=2^8-1 := by decide
private def slots27 : List (Entry 8 MixedBatch73M0S02Cols.rows 27 2 true) := [MixedBatch73M0S02R2P0001.slot0 27 9 rfl,MixedBatch73M0S02R2P0001.slot1 27 7 rfl]
private theorem full27 : unionBits (slots27.map Entry.mask)=2^8-1 := by decide
private def slots28 : List (Entry 8 MixedBatch73M0S02Cols.rows 28 2 true) := [MixedBatch73M0S02R2P0001.slot7 28 3 rfl,MixedBatch73M0S02R2P0001.slot8 28 3 rfl,MixedBatch73M0S02R2P0001.slot9 28 3 rfl,MixedBatch73M0S02R2P0001.slot10 28 3 rfl]
private theorem full28 : unionBits (slots28.map Entry.mask)=2^8-1 := by decide
private def slots29 : List (Entry 8 MixedBatch73M0S02Cols.rows 29 2 true) := [MixedBatch73M0S02R2P0001.slot7 29 0 rfl,MixedBatch73M0S02R2P0001.slot8 29 0 rfl,MixedBatch73M0S02R2P0001.slot9 29 0 rfl,MixedBatch73M0S02R2P0001.slot10 29 0 rfl]
private theorem full29 : unionBits (slots29.map Entry.mask)=2^8-1 := by decide
private def slots30 : List (Entry 8 MixedBatch73M0S02Cols.rows 30 2 true) := [MixedBatch73M0S02R2P0001.slot8 30 14 rfl,MixedBatch73M0S02R2P0001.slot9 30 5 rfl,MixedBatch73M0S02R2P0001.slot10 30 5 rfl,MixedBatch73M0S02R2P0001.slot11 30 3 rfl]
private theorem full30 : unionBits (slots30.map Entry.mask)=2^8-1 := by decide
private def slots31 : List (Entry 8 MixedBatch73M0S02Cols.rows 31 2 true) := [MixedBatch73M0S02R2P0001.slot8 31 10 rfl,MixedBatch73M0S02R2P0001.slot9 31 1 rfl,MixedBatch73M0S02R2P0001.slot10 31 1 rfl,MixedBatch73M0S02R2P0001.slot11 31 0 rfl]
private theorem full31 : unionBits (slots31.map Entry.mask)=2^8-1 := by decide
private def slots32 : List (Entry 8 MixedBatch73M0S02Cols.rows 32 2 true) := [MixedBatch73M0S02R2P0002.slot0 32 0 rfl,MixedBatch73M0S02R2P0002.slot1 32 0 rfl]
private theorem full32 : unionBits (slots32.map Entry.mask)=2^8-1 := by decide
private def slots33 : List (Entry 8 MixedBatch73M0S02Cols.rows 33 2 true) := [MixedBatch73M0S02R2P0002.slot0 33 3 rfl,MixedBatch73M0S02R2P0002.slot1 33 1 rfl]
private theorem full33 : unionBits (slots33.map Entry.mask)=2^8-1 := by decide
private def slots34 : List (Entry 8 MixedBatch73M0S02Cols.rows 34 2 true) := [MixedBatch73M0S02R2P0001.slot2 34 7 rfl,MixedBatch73M0S02R2P0001.slot3 34 7 rfl,MixedBatch73M0S02R2P0001.slot4 34 7 rfl,MixedBatch73M0S02R2P0001.slot5 34 7 rfl]
private theorem full34 : unionBits (slots34.map Entry.mask)=2^8-1 := by decide
private def slots35 : List (Entry 8 MixedBatch73M0S02Cols.rows 35 2 true) := [MixedBatch73M0S02R2P0001.slot2 35 2 rfl,MixedBatch73M0S02R2P0001.slot3 35 2 rfl,MixedBatch73M0S02R2P0001.slot4 35 2 rfl,MixedBatch73M0S02R2P0001.slot5 35 2 rfl]
private theorem full35 : unionBits (slots35.map Entry.mask)=2^8-1 := by decide
private def slots36 : List (Entry 8 MixedBatch73M0S02Cols.rows 36 2 true) := [MixedBatch73M0S02R2P0001.slot7 36 7 rfl,MixedBatch73M0S02R2P0001.slot8 36 7 rfl,MixedBatch73M0S02R2P0001.slot9 36 7 rfl,MixedBatch73M0S02R2P0001.slot10 36 7 rfl]
private theorem full36 : unionBits (slots36.map Entry.mask)=2^8-1 := by decide
private def slots37 : List (Entry 8 MixedBatch73M0S02Cols.rows 37 2 true) := [MixedBatch73M0S02R2P0001.slot7 37 2 rfl,MixedBatch73M0S02R2P0001.slot8 37 2 rfl,MixedBatch73M0S02R2P0001.slot9 37 2 rfl,MixedBatch73M0S02R2P0001.slot10 37 2 rfl]
private theorem full37 : unionBits (slots37.map Entry.mask)=2^8-1 := by decide
private def slots38 : List (Entry 8 MixedBatch73M0S02Cols.rows 38 2 true) := [MixedBatch73M0S02R2P0002.slot2 38 0 rfl,MixedBatch73M0S02R2P0002.slot3 38 0 rfl]
private theorem full38 : unionBits (slots38.map Entry.mask)=2^8-1 := by decide
private def slots39 : List (Entry 8 MixedBatch73M0S02Cols.rows 39 2 true) := [MixedBatch73M0S02R2P0001.slot3 39 11 rfl,MixedBatch73M0S02R2P0001.slot4 39 9 rfl,MixedBatch73M0S02R2P0001.slot5 39 9 rfl,MixedBatch73M0S02R2P0001.slot6 39 7 rfl]
private theorem full39 : unionBits (slots39.map Entry.mask)=2^8-1 := by decide
private def slots40 : List (Entry 8 MixedBatch73M0S02Cols.rows 40 2 true) := [MixedBatch73M0S02R2P0001.slot3 40 6 rfl,MixedBatch73M0S02R2P0001.slot4 40 4 rfl,MixedBatch73M0S02R2P0001.slot5 40 4 rfl,MixedBatch73M0S02R2P0001.slot6 40 2 rfl]
private theorem full40 : unionBits (slots40.map Entry.mask)=2^8-1 := by decide
private def slots41 : List (Entry 8 MixedBatch73M0S02Cols.rows 41 2 true) := [MixedBatch73M0S02R2P0001.slot8 41 11 rfl,MixedBatch73M0S02R2P0001.slot9 41 9 rfl,MixedBatch73M0S02R2P0001.slot10 41 9 rfl,MixedBatch73M0S02R2P0001.slot11 41 7 rfl]
private theorem full41 : unionBits (slots41.map Entry.mask)=2^8-1 := by decide
private def slots42 : List (Entry 8 MixedBatch73M0S02Cols.rows 42 2 true) := [MixedBatch73M0S02R2P0001.slot8 42 6 rfl,MixedBatch73M0S02R2P0001.slot9 42 4 rfl,MixedBatch73M0S02R2P0001.slot10 42 4 rfl,MixedBatch73M0S02R2P0001.slot11 42 2 rfl]
private theorem full42 : unionBits (slots42.map Entry.mask)=2^8-1 := by decide
private def slots43 : List (Entry 8 MixedBatch73M0S02Cols.rows 43 2 true) := [MixedBatch73M0S02R2P0002.slot2 43 2 rfl,MixedBatch73M0S02R2P0002.slot3 43 1 rfl]
private theorem full43 : unionBits (slots43.map Entry.mask)=2^8-1 := by decide
theorem charts (i : Fin 8) (s : Fin 44) : Nonempty (Packet true (MixedBatch73M0S02Cols.rows i) s 2) := by
  fin_cases s
  · exact entries_cover slots0 full0 i
  · exact entries_cover slots1 full1 i
  · exact entries_cover slots2 full2 i
  · exact entries_cover slots3 full3 i
  · exact entries_cover slots4 full4 i
  · exact entries_cover slots5 full5 i
  · exact entries_cover slots6 full6 i
  · exact entries_cover slots7 full7 i
  · exact entries_cover slots8 full8 i
  · exact entries_cover slots9 full9 i
  · exact entries_cover slots10 full10 i
  · exact entries_cover slots11 full11 i
  · exact entries_cover slots12 full12 i
  · exact entries_cover slots13 full13 i
  · exact entries_cover slots14 full14 i
  · exact entries_cover slots15 full15 i
  · exact entries_cover slots16 full16 i
  · exact entries_cover slots17 full17 i
  · exact entries_cover slots18 full18 i
  · exact entries_cover slots19 full19 i
  · exact entries_cover slots20 full20 i
  · exact entries_cover slots21 full21 i
  · exact entries_cover slots22 full22 i
  · exact entries_cover slots23 full23 i
  · exact entries_cover slots24 full24 i
  · exact entries_cover slots25 full25 i
  · exact entries_cover slots26 full26 i
  · exact entries_cover slots27 full27 i
  · exact entries_cover slots28 full28 i
  · exact entries_cover slots29 full29 i
  · exact entries_cover slots30 full30 i
  · exact entries_cover slots31 full31 i
  · exact entries_cover slots32 full32 i
  · exact entries_cover slots33 full33 i
  · exact entries_cover slots34 full34 i
  · exact entries_cover slots35 full35 i
  · exact entries_cover slots36 full36 i
  · exact entries_cover slots37 full37 i
  · exact entries_cover slots38 full38 i
  · exact entries_cover slots39 full39 i
  · exact entries_cover slots40 full40 i
  · exact entries_cover slots41 full41 i
  · exact entries_cover slots42 full42 i
  · exact entries_cover slots43 full43 i
end
end SquareHex.MixedMoves.MixedBatch73M0S02R2
#print axioms SquareHex.MixedMoves.MixedBatch73M0S02R2.charts
