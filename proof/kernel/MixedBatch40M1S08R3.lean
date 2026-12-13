import MixedBatch40M1S08R3P0000
import MixedBatch40M1S08R3P0001
namespace SquareHex.MixedMoves.MixedBatch40M1S08R3
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def slots0 : List (Entry 8 MixedBatch40M1S08Cols.rows 0 3 false) := [MixedBatch40M1S08R3P0000.slot0 0 0 rfl,MixedBatch40M1S08R3P0000.slot1 0 0 rfl,MixedBatch40M1S08R3P0000.slot2 0 0 rfl,MixedBatch40M1S08R3P0000.slot3 0 0 rfl]
private theorem full0 : unionBits (slots0.map Entry.mask)=2^8-1 := by decide
private def slots1 : List (Entry 8 MixedBatch40M1S08Cols.rows 1 3 false) := [MixedBatch40M1S08R3P0000.slot0 1 3 rfl,MixedBatch40M1S08R3P0000.slot1 1 3 rfl,MixedBatch40M1S08R3P0000.slot2 1 3 rfl,MixedBatch40M1S08R3P0000.slot3 1 3 rfl]
private theorem full1 : unionBits (slots1.map Entry.mask)=2^8-1 := by decide
private def slots2 : List (Entry 8 MixedBatch40M1S08Cols.rows 2 3 false) := [MixedBatch40M1S08R3P0000.slot4 2 0 rfl,MixedBatch40M1S08R3P0000.slot5 2 0 rfl,MixedBatch40M1S08R3P0000.slot6 2 0 rfl,MixedBatch40M1S08R3P0000.slot7 2 0 rfl,MixedBatch40M1S08R3P0000.slot8 2 0 rfl,MixedBatch40M1S08R3P0000.slot9 2 0 rfl,MixedBatch40M1S08R3P0000.slot10 2 0 rfl,MixedBatch40M1S08R3P0000.slot11 2 0 rfl]
private theorem full2 : unionBits (slots2.map Entry.mask)=2^8-1 := by decide
private def slots3 : List (Entry 8 MixedBatch40M1S08Cols.rows 3 3 false) := [MixedBatch40M1S08R3P0000.slot4 3 3 rfl,MixedBatch40M1S08R3P0000.slot5 3 3 rfl,MixedBatch40M1S08R3P0000.slot6 3 3 rfl,MixedBatch40M1S08R3P0000.slot7 3 3 rfl,MixedBatch40M1S08R3P0000.slot8 3 3 rfl,MixedBatch40M1S08R3P0000.slot9 3 3 rfl,MixedBatch40M1S08R3P0000.slot10 3 3 rfl,MixedBatch40M1S08R3P0000.slot11 3 3 rfl]
private theorem full3 : unionBits (slots3.map Entry.mask)=2^8-1 := by decide
private def slots4 : List (Entry 8 MixedBatch40M1S08Cols.rows 4 3 false) := [MixedBatch40M1S08R3P0001.slot0 4 8 rfl,MixedBatch40M1S08R3P0001.slot1 4 8 rfl,MixedBatch40M1S08R3P0001.slot2 4 8 rfl,MixedBatch40M1S08R3P0001.slot3 4 8 rfl]
private theorem full4 : unionBits (slots4.map Entry.mask)=2^8-1 := by decide
private def slots5 : List (Entry 8 MixedBatch40M1S08Cols.rows 5 3 false) := [MixedBatch40M1S08R3P0000.slot0 5 2 rfl,MixedBatch40M1S08R3P0000.slot1 5 2 rfl,MixedBatch40M1S08R3P0000.slot2 5 1 rfl,MixedBatch40M1S08R3P0000.slot3 5 1 rfl]
private theorem full5 : unionBits (slots5.map Entry.mask)=2^8-1 := by decide
private def slots6 : List (Entry 8 MixedBatch40M1S08Cols.rows 6 3 false) := [MixedBatch40M1S08R3P0000.slot0 6 7 rfl,MixedBatch40M1S08R3P0000.slot1 6 7 rfl,MixedBatch40M1S08R3P0000.slot2 6 5 rfl,MixedBatch40M1S08R3P0000.slot3 6 5 rfl]
private theorem full6 : unionBits (slots6.map Entry.mask)=2^8-1 := by decide
private def slots7 : List (Entry 8 MixedBatch40M1S08Cols.rows 7 3 false) := [MixedBatch40M1S08R3P0000.slot5 7 31 rfl,MixedBatch40M1S08R3P0000.slot6 7 12 rfl,MixedBatch40M1S08R3P0000.slot7 7 12 rfl,MixedBatch40M1S08R3P0000.slot8 7 1 rfl,MixedBatch40M1S08R3P0000.slot9 7 1 rfl,MixedBatch40M1S08R3P0000.slot10 7 1 rfl,MixedBatch40M1S08R3P0000.slot11 7 1 rfl,MixedBatch40M1S08R3P0001.slot4 7 0 rfl]
private theorem full7 : unionBits (slots7.map Entry.mask)=2^8-1 := by decide
private def slots8 : List (Entry 8 MixedBatch40M1S08Cols.rows 8 3 false) := [MixedBatch40M1S08R3P0000.slot5 8 23 rfl,MixedBatch40M1S08R3P0000.slot6 8 20 rfl,MixedBatch40M1S08R3P0000.slot7 8 20 rfl,MixedBatch40M1S08R3P0000.slot8 8 5 rfl,MixedBatch40M1S08R3P0000.slot9 8 5 rfl,MixedBatch40M1S08R3P0000.slot10 8 5 rfl,MixedBatch40M1S08R3P0000.slot11 8 5 rfl,MixedBatch40M1S08R3P0001.slot4 8 3 rfl]
private theorem full8 : unionBits (slots8.map Entry.mask)=2^8-1 := by decide
private def slots9 : List (Entry 8 MixedBatch40M1S08Cols.rows 9 3 false) := [MixedBatch40M1S08R3P0001.slot1 9 11 rfl,MixedBatch40M1S08R3P0001.slot2 9 15 rfl,MixedBatch40M1S08R3P0001.slot3 9 11 rfl,MixedBatch40M1S08R3P0001.slot5 9 8 rfl]
private theorem full9 : unionBits (slots9.map Entry.mask)=2^8-1 := by decide
private def slots10 : List (Entry 8 MixedBatch40M1S08Cols.rows 10 3 false) := [MixedBatch40M1S08R3P0000.slot0 10 8 rfl,MixedBatch40M1S08R3P0000.slot1 10 8 rfl,MixedBatch40M1S08R3P0000.slot2 10 8 rfl,MixedBatch40M1S08R3P0000.slot3 10 8 rfl]
private theorem full10 : unionBits (slots10.map Entry.mask)=2^8-1 := by decide
private def slots11 : List (Entry 8 MixedBatch40M1S08Cols.rows 11 3 false) := [MixedBatch40M1S08R3P0000.slot4 11 2 rfl,MixedBatch40M1S08R3P0000.slot5 11 2 rfl,MixedBatch40M1S08R3P0000.slot6 11 2 rfl,MixedBatch40M1S08R3P0000.slot7 11 2 rfl,MixedBatch40M1S08R3P0000.slot8 11 2 rfl,MixedBatch40M1S08R3P0000.slot9 11 2 rfl,MixedBatch40M1S08R3P0000.slot10 11 2 rfl,MixedBatch40M1S08R3P0000.slot11 11 2 rfl]
private theorem full11 : unionBits (slots11.map Entry.mask)=2^8-1 := by decide
private def slots12 : List (Entry 8 MixedBatch40M1S08Cols.rows 12 3 false) := [MixedBatch40M1S08R3P0000.slot0 12 14 rfl,MixedBatch40M1S08R3P0000.slot1 12 14 rfl,MixedBatch40M1S08R3P0000.slot2 12 11 rfl,MixedBatch40M1S08R3P0000.slot3 12 11 rfl]
private theorem full12 : unionBits (slots12.map Entry.mask)=2^8-1 := by decide
private def slots13 : List (Entry 8 MixedBatch40M1S08Cols.rows 13 3 false) := [MixedBatch40M1S08R3P0000.slot5 13 38 rfl,MixedBatch40M1S08R3P0000.slot6 13 6 rfl,MixedBatch40M1S08R3P0000.slot7 13 6 rfl,MixedBatch40M1S08R3P0000.slot8 13 4 rfl,MixedBatch40M1S08R3P0000.slot9 13 4 rfl,MixedBatch40M1S08R3P0000.slot10 13 4 rfl,MixedBatch40M1S08R3P0000.slot11 13 4 rfl,MixedBatch40M1S08R3P0001.slot4 13 2 rfl]
private theorem full13 : unionBits (slots13.map Entry.mask)=2^8-1 := by decide
private def slots14 : List (Entry 8 MixedBatch40M1S08Cols.rows 14 3 false) := [MixedBatch40M1S08R3P0000.slot5 14 30 rfl,MixedBatch40M1S08R3P0000.slot6 14 13 rfl,MixedBatch40M1S08R3P0000.slot7 14 13 rfl,MixedBatch40M1S08R3P0000.slot8 14 10 rfl,MixedBatch40M1S08R3P0000.slot9 14 10 rfl,MixedBatch40M1S08R3P0000.slot10 14 10 rfl,MixedBatch40M1S08R3P0000.slot11 14 10 rfl,MixedBatch40M1S08R3P0001.slot4 14 7 rfl]
private theorem full14 : unionBits (slots14.map Entry.mask)=2^8-1 := by decide
private def slots15 : List (Entry 8 MixedBatch40M1S08Cols.rows 15 3 false) := [MixedBatch40M1S08R3P0001.slot6 15 3 rfl,MixedBatch40M1S08R3P0001.slot7 15 3 rfl,MixedBatch40M1S08R3P0001.slot8 15 3 rfl,MixedBatch40M1S08R3P0001.slot9 15 3 rfl]
private theorem full15 : unionBits (slots15.map Entry.mask)=2^8-1 := by decide
private def slots16 : List (Entry 8 MixedBatch40M1S08Cols.rows 16 3 false) := [MixedBatch40M1S08R3P0000.slot4 16 7 rfl,MixedBatch40M1S08R3P0000.slot5 16 7 rfl,MixedBatch40M1S08R3P0000.slot6 16 7 rfl,MixedBatch40M1S08R3P0000.slot7 16 7 rfl,MixedBatch40M1S08R3P0000.slot8 16 7 rfl,MixedBatch40M1S08R3P0000.slot9 16 7 rfl,MixedBatch40M1S08R3P0000.slot10 16 7 rfl,MixedBatch40M1S08R3P0000.slot11 16 7 rfl]
private theorem full16 : unionBits (slots16.map Entry.mask)=2^8-1 := by decide
private def slots17 : List (Entry 8 MixedBatch40M1S08Cols.rows 17 3 false) := [MixedBatch40M1S08R3P0001.slot6 17 7 rfl,MixedBatch40M1S08R3P0001.slot7 17 7 rfl,MixedBatch40M1S08R3P0001.slot8 17 5 rfl,MixedBatch40M1S08R3P0001.slot9 17 5 rfl]
private theorem full17 : unionBits (slots17.map Entry.mask)=2^8-1 := by decide
private def slots18 : List (Entry 8 MixedBatch40M1S08Cols.rows 18 3 false) := [MixedBatch40M1S08R3P0001.slot6 18 0 rfl,MixedBatch40M1S08R3P0001.slot7 18 0 rfl,MixedBatch40M1S08R3P0001.slot8 18 0 rfl,MixedBatch40M1S08R3P0001.slot9 18 0 rfl]
private theorem full18 : unionBits (slots18.map Entry.mask)=2^8-1 := by decide
private def slots19 : List (Entry 8 MixedBatch40M1S08Cols.rows 19 3 false) := [MixedBatch40M1S08R3P0001.slot6 19 2 rfl,MixedBatch40M1S08R3P0001.slot7 19 2 rfl,MixedBatch40M1S08R3P0001.slot8 19 1 rfl,MixedBatch40M1S08R3P0001.slot9 19 1 rfl]
private theorem full19 : unionBits (slots19.map Entry.mask)=2^8-1 := by decide
private def slots20 : List (Entry 8 MixedBatch40M1S08Cols.rows 20 3 false) := [MixedBatch40M1S08R3P0000.slot5 20 15 rfl,MixedBatch40M1S08R3P0000.slot6 20 28 rfl,MixedBatch40M1S08R3P0000.slot7 20 15 rfl,MixedBatch40M1S08R3P0000.slot8 20 11 rfl,MixedBatch40M1S08R3P0000.slot9 20 11 rfl,MixedBatch40M1S08R3P0000.slot10 20 11 rfl,MixedBatch40M1S08R3P0000.slot11 20 11 rfl,MixedBatch40M1S08R3P0001.slot4 20 8 rfl]
private theorem full20 : unionBits (slots20.map Entry.mask)=2^8-1 := by decide
private def slots21 : List (Entry 8 MixedBatch40M1S08Cols.rows 21 3 false) := [MixedBatch40M1S08R3P0001.slot1 21 5 rfl,MixedBatch40M1S08R3P0001.slot2 21 24 rfl,MixedBatch40M1S08R3P0001.slot3 21 5 rfl,MixedBatch40M1S08R3P0001.slot5 21 3 rfl]
private theorem full21 : unionBits (slots21.map Entry.mask)=2^8-1 := by decide
private def slots22 : List (Entry 8 MixedBatch40M1S08Cols.rows 22 3 false) := [MixedBatch40M1S08R3P0000.slot5 22 22 rfl,MixedBatch40M1S08R3P0000.slot6 22 21 rfl,MixedBatch40M1S08R3P0000.slot7 22 21 rfl,MixedBatch40M1S08R3P0000.slot8 22 18 rfl,MixedBatch40M1S08R3P0000.slot9 22 18 rfl,MixedBatch40M1S08R3P0000.slot10 22 18 rfl,MixedBatch40M1S08R3P0000.slot11 22 18 rfl,MixedBatch40M1S08R3P0001.slot4 22 14 rfl]
private theorem full22 : unionBits (slots22.map Entry.mask)=2^8-1 := by decide
private def slots23 : List (Entry 8 MixedBatch40M1S08Cols.rows 23 3 false) := [MixedBatch40M1S08R3P0001.slot6 23 8 rfl,MixedBatch40M1S08R3P0001.slot7 23 8 rfl,MixedBatch40M1S08R3P0001.slot8 23 8 rfl,MixedBatch40M1S08R3P0001.slot9 23 8 rfl]
private theorem full23 : unionBits (slots23.map Entry.mask)=2^8-1 := by decide
private def slots24 : List (Entry 8 MixedBatch40M1S08Cols.rows 24 3 false) := [MixedBatch40M1S08R3P0001.slot1 24 1 rfl,MixedBatch40M1S08R3P0001.slot2 24 35 rfl,MixedBatch40M1S08R3P0001.slot3 24 1 rfl,MixedBatch40M1S08R3P0001.slot5 24 0 rfl]
private theorem full24 : unionBits (slots24.map Entry.mask)=2^8-1 := by decide
private def slots25 : List (Entry 8 MixedBatch40M1S08Cols.rows 25 3 false) := [MixedBatch40M1S08R3P0001.slot0 25 0 rfl,MixedBatch40M1S08R3P0001.slot1 25 0 rfl,MixedBatch40M1S08R3P0001.slot2 25 0 rfl,MixedBatch40M1S08R3P0001.slot3 25 0 rfl]
private theorem full25 : unionBits (slots25.map Entry.mask)=2^8-1 := by decide
private def slots26 : List (Entry 8 MixedBatch40M1S08Cols.rows 26 3 false) := [MixedBatch40M1S08R3P0001.slot6 26 14 rfl,MixedBatch40M1S08R3P0001.slot7 26 14 rfl,MixedBatch40M1S08R3P0001.slot8 26 11 rfl,MixedBatch40M1S08R3P0001.slot9 26 11 rfl]
private theorem full26 : unionBits (slots26.map Entry.mask)=2^8-1 := by decide
private def slots27 : List (Entry 8 MixedBatch40M1S08Cols.rows 27 3 false) := [MixedBatch40M1S08R3P0000.slot4 27 14 rfl,MixedBatch40M1S08R3P0000.slot5 27 14 rfl,MixedBatch40M1S08R3P0000.slot6 27 14 rfl,MixedBatch40M1S08R3P0000.slot7 27 14 rfl,MixedBatch40M1S08R3P0000.slot8 27 14 rfl,MixedBatch40M1S08R3P0000.slot9 27 14 rfl,MixedBatch40M1S08R3P0000.slot10 27 14 rfl,MixedBatch40M1S08R3P0000.slot11 27 14 rfl]
private theorem full27 : unionBits (slots27.map Entry.mask)=2^8-1 := by decide
private def slots28 : List (Entry 8 MixedBatch40M1S08Cols.rows 28 3 false) := [MixedBatch40M1S08R3P0001.slot0 28 3 rfl,MixedBatch40M1S08R3P0001.slot1 28 3 rfl,MixedBatch40M1S08R3P0001.slot2 28 3 rfl,MixedBatch40M1S08R3P0001.slot3 28 3 rfl]
private theorem full28 : unionBits (slots28.map Entry.mask)=2^8-1 := by decide
private def slots29 : List (Entry 8 MixedBatch40M1S08Cols.rows 29 3 false) := [MixedBatch40M1S08R3P0000.slot4 29 8 rfl,MixedBatch40M1S08R3P0000.slot5 29 8 rfl,MixedBatch40M1S08R3P0000.slot6 29 8 rfl,MixedBatch40M1S08R3P0000.slot7 29 8 rfl,MixedBatch40M1S08R3P0000.slot8 29 8 rfl,MixedBatch40M1S08R3P0000.slot9 29 8 rfl,MixedBatch40M1S08R3P0000.slot10 29 8 rfl,MixedBatch40M1S08R3P0000.slot11 29 8 rfl]
private theorem full29 : unionBits (slots29.map Entry.mask)=2^8-1 := by decide
theorem charts (i : Fin 8) (s : Fin 30) : Nonempty (Packet false (MixedBatch40M1S08Cols.rows i) s 3) := by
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
end
end SquareHex.MixedMoves.MixedBatch40M1S08R3
#print axioms SquareHex.MixedMoves.MixedBatch40M1S08R3.charts
