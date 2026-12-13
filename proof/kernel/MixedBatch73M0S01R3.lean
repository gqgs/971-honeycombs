import MixedBatch73M0S01R3P0000
import MixedBatch73M0S01R3P0001
import MixedBatch73M0S01R3P0002
namespace SquareHex.MixedMoves.MixedBatch73M0S01R3
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def slots0 : List (Entry 8 MixedBatch73M0S01Cols.rows 0 3 true) := [MixedBatch73M0S01R3P0000.slot0 0 0 rfl,MixedBatch73M0S01R3P0000.slot1 0 0 rfl]
private theorem full0 : unionBits (slots0.map Entry.mask)=2^8-1 := by decide
private def slots1 : List (Entry 8 MixedBatch73M0S01Cols.rows 1 3 true) := [MixedBatch73M0S01R3P0000.slot2 1 0 rfl,MixedBatch73M0S01R3P0000.slot3 1 0 rfl,MixedBatch73M0S01R3P0000.slot4 1 0 rfl,MixedBatch73M0S01R3P0000.slot5 1 0 rfl]
private theorem full1 : unionBits (slots1.map Entry.mask)=2^8-1 := by decide
private def slots2 : List (Entry 8 MixedBatch73M0S01Cols.rows 2 3 true) := [MixedBatch73M0S01R3P0000.slot2 2 3 rfl,MixedBatch73M0S01R3P0000.slot3 2 3 rfl,MixedBatch73M0S01R3P0000.slot4 2 3 rfl,MixedBatch73M0S01R3P0000.slot5 2 3 rfl]
private theorem full2 : unionBits (slots2.map Entry.mask)=2^8-1 := by decide
private def slots3 : List (Entry 8 MixedBatch73M0S01Cols.rows 3 3 true) := [MixedBatch73M0S01R3P0000.slot6 3 8 rfl,MixedBatch73M0S01R3P0000.slot7 3 8 rfl,MixedBatch73M0S01R3P0000.slot8 3 8 rfl,MixedBatch73M0S01R3P0000.slot9 3 8 rfl]
private theorem full3 : unionBits (slots3.map Entry.mask)=2^8-1 := by decide
private def slots4 : List (Entry 8 MixedBatch73M0S01Cols.rows 4 3 true) := [MixedBatch73M0S01R3P0000.slot6 4 14 rfl,MixedBatch73M0S01R3P0000.slot7 4 14 rfl,MixedBatch73M0S01R3P0000.slot8 4 14 rfl,MixedBatch73M0S01R3P0000.slot9 4 14 rfl]
private theorem full4 : unionBits (slots4.map Entry.mask)=2^8-1 := by decide
private def slots5 : List (Entry 8 MixedBatch73M0S01Cols.rows 5 3 true) := [MixedBatch73M0S01R3P0000.slot2 5 8 rfl,MixedBatch73M0S01R3P0000.slot3 5 8 rfl,MixedBatch73M0S01R3P0000.slot4 5 8 rfl,MixedBatch73M0S01R3P0000.slot5 5 8 rfl]
private theorem full5 : unionBits (slots5.map Entry.mask)=2^8-1 := by decide
private def slots6 : List (Entry 8 MixedBatch73M0S01Cols.rows 6 3 true) := [MixedBatch73M0S01R3P0000.slot6 6 3 rfl,MixedBatch73M0S01R3P0000.slot7 6 3 rfl,MixedBatch73M0S01R3P0000.slot8 6 3 rfl,MixedBatch73M0S01R3P0000.slot9 6 3 rfl]
private theorem full6 : unionBits (slots6.map Entry.mask)=2^8-1 := by decide
private def slots7 : List (Entry 8 MixedBatch73M0S01Cols.rows 7 3 true) := [MixedBatch73M0S01R3P0000.slot6 7 0 rfl,MixedBatch73M0S01R3P0000.slot7 7 0 rfl,MixedBatch73M0S01R3P0000.slot8 7 0 rfl,MixedBatch73M0S01R3P0000.slot9 7 0 rfl]
private theorem full7 : unionBits (slots7.map Entry.mask)=2^8-1 := by decide
private def slots8 : List (Entry 8 MixedBatch73M0S01Cols.rows 8 3 true) := [MixedBatch73M0S01R3P0000.slot10 8 0 rfl,MixedBatch73M0S01R3P0000.slot11 8 0 rfl,MixedBatch73M0S01R3P0001.slot0 8 0 rfl,MixedBatch73M0S01R3P0001.slot1 8 0 rfl]
private theorem full8 : unionBits (slots8.map Entry.mask)=2^8-1 := by decide
private def slots9 : List (Entry 8 MixedBatch73M0S01Cols.rows 9 3 true) := [MixedBatch73M0S01R3P0000.slot10 9 3 rfl,MixedBatch73M0S01R3P0000.slot11 9 3 rfl,MixedBatch73M0S01R3P0001.slot0 9 3 rfl,MixedBatch73M0S01R3P0001.slot1 9 3 rfl]
private theorem full9 : unionBits (slots9.map Entry.mask)=2^8-1 := by decide
private def slots10 : List (Entry 8 MixedBatch73M0S01Cols.rows 10 3 true) := [MixedBatch73M0S01R3P0001.slot2 10 0 rfl,MixedBatch73M0S01R3P0001.slot3 10 0 rfl,MixedBatch73M0S01R3P0001.slot4 10 0 rfl,MixedBatch73M0S01R3P0001.slot5 10 0 rfl]
private theorem full10 : unionBits (slots10.map Entry.mask)=2^8-1 := by decide
private def slots11 : List (Entry 8 MixedBatch73M0S01Cols.rows 11 3 true) := [MixedBatch73M0S01R3P0000.slot6 11 7 rfl,MixedBatch73M0S01R3P0000.slot7 11 7 rfl,MixedBatch73M0S01R3P0000.slot8 11 7 rfl,MixedBatch73M0S01R3P0000.slot9 11 7 rfl]
private theorem full11 : unionBits (slots11.map Entry.mask)=2^8-1 := by decide
private def slots12 : List (Entry 8 MixedBatch73M0S01Cols.rows 12 3 true) := [MixedBatch73M0S01R3P0000.slot6 12 2 rfl,MixedBatch73M0S01R3P0000.slot7 12 2 rfl,MixedBatch73M0S01R3P0000.slot8 12 2 rfl,MixedBatch73M0S01R3P0000.slot9 12 2 rfl]
private theorem full12 : unionBits (slots12.map Entry.mask)=2^8-1 := by decide
private def slots13 : List (Entry 8 MixedBatch73M0S01Cols.rows 13 3 true) := [MixedBatch73M0S01R3P0000.slot10 13 2 rfl,MixedBatch73M0S01R3P0000.slot11 13 2 rfl,MixedBatch73M0S01R3P0001.slot0 13 2 rfl,MixedBatch73M0S01R3P0001.slot1 13 2 rfl]
private theorem full13 : unionBits (slots13.map Entry.mask)=2^8-1 := by decide
private def slots14 : List (Entry 8 MixedBatch73M0S01Cols.rows 14 3 true) := [MixedBatch73M0S01R3P0000.slot10 14 7 rfl,MixedBatch73M0S01R3P0000.slot11 14 7 rfl,MixedBatch73M0S01R3P0001.slot0 14 7 rfl,MixedBatch73M0S01R3P0001.slot1 14 7 rfl]
private theorem full14 : unionBits (slots14.map Entry.mask)=2^8-1 := by decide
private def slots15 : List (Entry 8 MixedBatch73M0S01Cols.rows 15 3 true) := [MixedBatch73M0S01R3P0001.slot6 15 0 rfl,MixedBatch73M0S01R3P0001.slot7 15 0 rfl,MixedBatch73M0S01R3P0001.slot8 15 0 rfl,MixedBatch73M0S01R3P0001.slot9 15 0 rfl]
private theorem full15 : unionBits (slots15.map Entry.mask)=2^8-1 := by decide
private def slots16 : List (Entry 8 MixedBatch73M0S01Cols.rows 16 3 true) := [MixedBatch73M0S01R3P0001.slot6 16 3 rfl,MixedBatch73M0S01R3P0001.slot7 16 3 rfl,MixedBatch73M0S01R3P0001.slot8 16 3 rfl,MixedBatch73M0S01R3P0001.slot9 16 3 rfl]
private theorem full16 : unionBits (slots16.map Entry.mask)=2^8-1 := by decide
private def slots17 : List (Entry 8 MixedBatch73M0S01Cols.rows 17 3 true) := [MixedBatch73M0S01R3P0000.slot10 17 8 rfl,MixedBatch73M0S01R3P0000.slot11 17 8 rfl,MixedBatch73M0S01R3P0001.slot0 17 8 rfl,MixedBatch73M0S01R3P0001.slot1 17 8 rfl]
private theorem full17 : unionBits (slots17.map Entry.mask)=2^8-1 := by decide
private def slots18 : List (Entry 8 MixedBatch73M0S01Cols.rows 18 3 true) := [MixedBatch73M0S01R3P0001.slot2 18 2 rfl,MixedBatch73M0S01R3P0001.slot3 18 2 rfl,MixedBatch73M0S01R3P0001.slot4 18 2 rfl,MixedBatch73M0S01R3P0001.slot5 18 2 rfl]
private theorem full18 : unionBits (slots18.map Entry.mask)=2^8-1 := by decide
private def slots19 : List (Entry 8 MixedBatch73M0S01Cols.rows 19 3 true) := [MixedBatch73M0S01R3P0000.slot10 19 14 rfl,MixedBatch73M0S01R3P0000.slot11 19 14 rfl,MixedBatch73M0S01R3P0001.slot0 19 14 rfl,MixedBatch73M0S01R3P0001.slot1 19 14 rfl]
private theorem full19 : unionBits (slots19.map Entry.mask)=2^8-1 := by decide
private def slots20 : List (Entry 8 MixedBatch73M0S01Cols.rows 20 3 true) := [MixedBatch73M0S01R3P0001.slot6 20 2 rfl,MixedBatch73M0S01R3P0001.slot7 20 2 rfl,MixedBatch73M0S01R3P0001.slot8 20 2 rfl,MixedBatch73M0S01R3P0001.slot9 20 2 rfl]
private theorem full20 : unionBits (slots20.map Entry.mask)=2^8-1 := by decide
private def slots21 : List (Entry 8 MixedBatch73M0S01Cols.rows 21 3 true) := [MixedBatch73M0S01R3P0001.slot2 21 7 rfl,MixedBatch73M0S01R3P0001.slot3 21 7 rfl,MixedBatch73M0S01R3P0001.slot4 21 7 rfl,MixedBatch73M0S01R3P0001.slot5 21 7 rfl]
private theorem full21 : unionBits (slots21.map Entry.mask)=2^8-1 := by decide
private def slots22 : List (Entry 8 MixedBatch73M0S01Cols.rows 22 3 true) := [MixedBatch73M0S01R3P0001.slot3 22 13 rfl,MixedBatch73M0S01R3P0001.slot4 22 10 rfl,MixedBatch73M0S01R3P0001.slot5 22 10 rfl,MixedBatch73M0S01R3P0001.slot10 22 0 rfl]
private theorem full22 : unionBits (slots22.map Entry.mask)=2^8-1 := by decide
private def slots23 : List (Entry 8 MixedBatch73M0S01Cols.rows 23 3 true) := [MixedBatch73M0S01R3P0001.slot6 23 7 rfl,MixedBatch73M0S01R3P0001.slot7 23 6 rfl,MixedBatch73M0S01R3P0001.slot8 23 4 rfl,MixedBatch73M0S01R3P0001.slot9 23 4 rfl]
private theorem full23 : unionBits (slots23.map Entry.mask)=2^8-1 := by decide
private def slots24 : List (Entry 8 MixedBatch73M0S01Cols.rows 24 3 true) := [MixedBatch73M0S01R3P0000.slot11 24 23 rfl,MixedBatch73M0S01R3P0001.slot0 24 18 rfl,MixedBatch73M0S01R3P0001.slot1 24 18 rfl,MixedBatch73M0S01R3P0001.slot11 24 8 rfl]
private theorem full24 : unionBits (slots24.map Entry.mask)=2^8-1 := by decide
private def slots25 : List (Entry 8 MixedBatch73M0S01Cols.rows 25 3 true) := [MixedBatch73M0S01R3P0001.slot3 25 6 rfl,MixedBatch73M0S01R3P0001.slot4 25 4 rfl,MixedBatch73M0S01R3P0001.slot5 25 4 rfl,MixedBatch73M0S01R3P0001.slot10 25 3 rfl]
private theorem full25 : unionBits (slots25.map Entry.mask)=2^8-1 := by decide
private def slots26 : List (Entry 8 MixedBatch73M0S01Cols.rows 26 3 true) := [MixedBatch73M0S01R3P0000.slot11 26 15 rfl,MixedBatch73M0S01R3P0001.slot0 26 11 rfl,MixedBatch73M0S01R3P0001.slot1 26 11 rfl,MixedBatch73M0S01R3P0001.slot11 26 14 rfl]
private theorem full26 : unionBits (slots26.map Entry.mask)=2^8-1 := by decide
private def slots27 : List (Entry 8 MixedBatch73M0S01Cols.rows 27 3 true) := [MixedBatch73M0S01R3P0001.slot6 27 8 rfl,MixedBatch73M0S01R3P0001.slot7 27 8 rfl,MixedBatch73M0S01R3P0001.slot8 27 5 rfl,MixedBatch73M0S01R3P0001.slot9 27 5 rfl]
private theorem full27 : unionBits (slots27.map Entry.mask)=2^8-1 := by decide
private def slots28 : List (Entry 8 MixedBatch73M0S01Cols.rows 28 3 true) := [MixedBatch73M0S01R3P0001.slot6 28 14 rfl,MixedBatch73M0S01R3P0001.slot7 28 12 rfl,MixedBatch73M0S01R3P0001.slot8 28 1 rfl,MixedBatch73M0S01R3P0001.slot9 28 1 rfl]
private theorem full28 : unionBits (slots28.map Entry.mask)=2^8-1 := by decide
private def slots29 : List (Entry 8 MixedBatch73M0S01Cols.rows 29 3 true) := [MixedBatch73M0S01R3P0000.slot11 29 34 rfl,MixedBatch73M0S01R3P0001.slot0 29 10 rfl,MixedBatch73M0S01R3P0001.slot1 29 10 rfl,MixedBatch73M0S01R3P0001.slot11 29 3 rfl]
private theorem full29 : unionBits (slots29.map Entry.mask)=2^8-1 := by decide
private def slots30 : List (Entry 8 MixedBatch73M0S01Cols.rows 30 3 true) := [MixedBatch73M0S01R3P0000.slot11 30 46 rfl,MixedBatch73M0S01R3P0001.slot0 30 4 rfl,MixedBatch73M0S01R3P0001.slot1 30 4 rfl,MixedBatch73M0S01R3P0001.slot11 30 0 rfl]
private theorem full30 : unionBits (slots30.map Entry.mask)=2^8-1 := by decide
private def slots31 : List (Entry 8 MixedBatch73M0S01Cols.rows 31 3 true) := [MixedBatch73M0S01R3P0000.slot7 31 4 rfl,MixedBatch73M0S01R3P0000.slot8 31 46 rfl,MixedBatch73M0S01R3P0000.slot9 31 4 rfl,MixedBatch73M0S01R3P0002.slot0 31 0 rfl]
private theorem full31 : unionBits (slots31.map Entry.mask)=2^8-1 := by decide
private def slots32 : List (Entry 8 MixedBatch73M0S01Cols.rows 32 3 true) := [MixedBatch73M0S01R3P0000.slot7 32 10 rfl,MixedBatch73M0S01R3P0000.slot8 32 34 rfl,MixedBatch73M0S01R3P0000.slot9 32 10 rfl,MixedBatch73M0S01R3P0002.slot0 32 3 rfl]
private theorem full32 : unionBits (slots32.map Entry.mask)=2^8-1 := by decide
private def slots33 : List (Entry 8 MixedBatch73M0S01Cols.rows 33 3 true) := [MixedBatch73M0S01R3P0001.slot3 33 12 rfl,MixedBatch73M0S01R3P0001.slot4 33 1 rfl,MixedBatch73M0S01R3P0001.slot5 33 1 rfl,MixedBatch73M0S01R3P0001.slot10 33 8 rfl]
private theorem full33 : unionBits (slots33.map Entry.mask)=2^8-1 := by decide
private def slots34 : List (Entry 8 MixedBatch73M0S01Cols.rows 34 3 true) := [MixedBatch73M0S01R3P0000.slot11 34 24 rfl,MixedBatch73M0S01R3P0001.slot0 34 5 rfl,MixedBatch73M0S01R3P0001.slot1 34 5 rfl,MixedBatch73M0S01R3P0001.slot11 34 7 rfl]
private theorem full34 : unionBits (slots34.map Entry.mask)=2^8-1 := by decide
private def slots35 : List (Entry 8 MixedBatch73M0S01Cols.rows 35 3 true) := [MixedBatch73M0S01R3P0000.slot11 35 35 rfl,MixedBatch73M0S01R3P0001.slot0 35 1 rfl,MixedBatch73M0S01R3P0001.slot1 35 1 rfl,MixedBatch73M0S01R3P0001.slot11 35 2 rfl]
private theorem full35 : unionBits (slots35.map Entry.mask)=2^8-1 := by decide
private def slots36 : List (Entry 8 MixedBatch73M0S01Cols.rows 36 3 true) := [MixedBatch73M0S01R3P0000.slot7 36 1 rfl,MixedBatch73M0S01R3P0000.slot8 36 35 rfl,MixedBatch73M0S01R3P0000.slot9 36 1 rfl,MixedBatch73M0S01R3P0002.slot0 36 2 rfl]
private theorem full36 : unionBits (slots36.map Entry.mask)=2^8-1 := by decide
private def slots37 : List (Entry 8 MixedBatch73M0S01Cols.rows 37 3 true) := [MixedBatch73M0S01R3P0000.slot7 37 5 rfl,MixedBatch73M0S01R3P0000.slot8 37 24 rfl,MixedBatch73M0S01R3P0000.slot9 37 5 rfl,MixedBatch73M0S01R3P0002.slot0 37 7 rfl]
private theorem full37 : unionBits (slots37.map Entry.mask)=2^8-1 := by decide
private def slots38 : List (Entry 8 MixedBatch73M0S01Cols.rows 38 3 true) := [MixedBatch73M0S01R3P0000.slot3 38 15 rfl,MixedBatch73M0S01R3P0000.slot4 38 11 rfl,MixedBatch73M0S01R3P0000.slot5 38 11 rfl,MixedBatch73M0S01R3P0002.slot1 38 0 rfl]
private theorem full38 : unionBits (slots38.map Entry.mask)=2^8-1 := by decide
private def slots39 : List (Entry 8 MixedBatch73M0S01Cols.rows 39 3 true) := [MixedBatch73M0S01R3P0000.slot7 39 18 rfl,MixedBatch73M0S01R3P0000.slot8 39 23 rfl,MixedBatch73M0S01R3P0000.slot9 39 18 rfl,MixedBatch73M0S01R3P0002.slot0 39 8 rfl]
private theorem full39 : unionBits (slots39.map Entry.mask)=2^8-1 := by decide
private def slots40 : List (Entry 8 MixedBatch73M0S01Cols.rows 40 3 true) := [MixedBatch73M0S01R3P0000.slot7 40 11 rfl,MixedBatch73M0S01R3P0000.slot8 40 15 rfl,MixedBatch73M0S01R3P0000.slot9 40 11 rfl,MixedBatch73M0S01R3P0002.slot0 40 14 rfl]
private theorem full40 : unionBits (slots40.map Entry.mask)=2^8-1 := by decide
private def slots41 : List (Entry 8 MixedBatch73M0S01Cols.rows 41 3 true) := [MixedBatch73M0S01R3P0000.slot3 41 23 rfl,MixedBatch73M0S01R3P0000.slot4 41 5 rfl,MixedBatch73M0S01R3P0000.slot5 41 5 rfl,MixedBatch73M0S01R3P0002.slot1 41 2 rfl]
private theorem full41 : unionBits (slots41.map Entry.mask)=2^8-1 := by decide
private def slots42 : List (Entry 8 MixedBatch73M0S01Cols.rows 42 3 true) := [MixedBatch73M0S01R3P0000.slot3 42 31 rfl,MixedBatch73M0S01R3P0000.slot4 42 1 rfl,MixedBatch73M0S01R3P0000.slot5 42 1 rfl,MixedBatch73M0S01R3P0002.slot1 42 7 rfl]
private theorem full42 : unionBits (slots42.map Entry.mask)=2^8-1 := by decide
private def slots43 : List (Entry 8 MixedBatch73M0S01Cols.rows 43 3 true) := [MixedBatch73M0S01R3P0000.slot1 43 1 rfl,MixedBatch73M0S01R3P0002.slot2 43 0 rfl]
private theorem full43 : unionBits (slots43.map Entry.mask)=2^8-1 := by decide
theorem charts (i : Fin 8) (s : Fin 44) : Nonempty (Packet true (MixedBatch73M0S01Cols.rows i) s 3) := by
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
end SquareHex.MixedMoves.MixedBatch73M0S01R3
#print axioms SquareHex.MixedMoves.MixedBatch73M0S01R3.charts
