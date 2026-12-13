import MixedBatch40M1S08R2P0000
import MixedBatch40M1S08R2P0001
namespace SquareHex.MixedMoves.MixedBatch40M1S08R2
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def slots0 : List (Entry 8 MixedBatch40M1S08Cols.rows 0 2 false) := [MixedBatch40M1S08R2P0000.slot0 0 0 rfl,MixedBatch40M1S08R2P0000.slot1 0 0 rfl]
private theorem full0 : unionBits (slots0.map Entry.mask)=2^8-1 := by decide
private def slots1 : List (Entry 8 MixedBatch40M1S08Cols.rows 1 2 false) := [MixedBatch40M1S08R2P0000.slot2 1 3 rfl,MixedBatch40M1S08R2P0000.slot3 1 3 rfl,MixedBatch40M1S08R2P0000.slot4 1 3 rfl,MixedBatch40M1S08R2P0000.slot5 1 3 rfl]
private theorem full1 : unionBits (slots1.map Entry.mask)=2^8-1 := by decide
private def slots2 : List (Entry 8 MixedBatch40M1S08Cols.rows 2 2 false) := [MixedBatch40M1S08R2P0000.slot2 2 0 rfl,MixedBatch40M1S08R2P0000.slot3 2 0 rfl,MixedBatch40M1S08R2P0000.slot4 2 0 rfl,MixedBatch40M1S08R2P0000.slot5 2 0 rfl]
private theorem full2 : unionBits (slots2.map Entry.mask)=2^8-1 := by decide
private def slots3 : List (Entry 8 MixedBatch40M1S08Cols.rows 3 2 false) := [MixedBatch40M1S08R2P0000.slot6 3 2 rfl,MixedBatch40M1S08R2P0000.slot7 3 2 rfl,MixedBatch40M1S08R2P0000.slot8 3 2 rfl,MixedBatch40M1S08R2P0000.slot9 3 2 rfl]
private theorem full3 : unionBits (slots3.map Entry.mask)=2^8-1 := by decide
private def slots4 : List (Entry 8 MixedBatch40M1S08Cols.rows 4 2 false) := [MixedBatch40M1S08R2P0000.slot6 4 7 rfl,MixedBatch40M1S08R2P0000.slot7 4 7 rfl,MixedBatch40M1S08R2P0000.slot8 4 7 rfl,MixedBatch40M1S08R2P0000.slot9 4 7 rfl]
private theorem full4 : unionBits (slots4.map Entry.mask)=2^8-1 := by decide
private def slots5 : List (Entry 8 MixedBatch40M1S08Cols.rows 5 2 false) := [MixedBatch40M1S08R2P0000.slot0 5 2 rfl,MixedBatch40M1S08R2P0000.slot1 5 1 rfl]
private theorem full5 : unionBits (slots5.map Entry.mask)=2^8-1 := by decide
private def slots6 : List (Entry 8 MixedBatch40M1S08Cols.rows 6 2 false) := [MixedBatch40M1S08R2P0000.slot3 6 14 rfl,MixedBatch40M1S08R2P0000.slot4 6 5 rfl,MixedBatch40M1S08R2P0000.slot5 6 5 rfl,MixedBatch40M1S08R2P0000.slot10 6 3 rfl]
private theorem full6 : unionBits (slots6.map Entry.mask)=2^8-1 := by decide
private def slots7 : List (Entry 8 MixedBatch40M1S08Cols.rows 7 2 false) := [MixedBatch40M1S08R2P0000.slot3 7 10 rfl,MixedBatch40M1S08R2P0000.slot4 7 1 rfl,MixedBatch40M1S08R2P0000.slot5 7 1 rfl,MixedBatch40M1S08R2P0000.slot10 7 0 rfl]
private theorem full7 : unionBits (slots7.map Entry.mask)=2^8-1 := by decide
private def slots8 : List (Entry 8 MixedBatch40M1S08Cols.rows 8 2 false) := [MixedBatch40M1S08R2P0000.slot7 8 4 rfl,MixedBatch40M1S08R2P0000.slot8 8 6 rfl,MixedBatch40M1S08R2P0000.slot9 8 4 rfl,MixedBatch40M1S08R2P0000.slot11 8 2 rfl]
private theorem full8 : unionBits (slots8.map Entry.mask)=2^8-1 := by decide
private def slots9 : List (Entry 8 MixedBatch40M1S08Cols.rows 9 2 false) := [MixedBatch40M1S08R2P0000.slot7 9 9 rfl,MixedBatch40M1S08R2P0000.slot8 9 11 rfl,MixedBatch40M1S08R2P0000.slot9 9 9 rfl,MixedBatch40M1S08R2P0000.slot11 9 7 rfl]
private theorem full9 : unionBits (slots9.map Entry.mask)=2^8-1 := by decide
private def slots10 : List (Entry 8 MixedBatch40M1S08Cols.rows 10 2 false) := [MixedBatch40M1S08R2P0000.slot2 10 7 rfl,MixedBatch40M1S08R2P0000.slot3 10 7 rfl,MixedBatch40M1S08R2P0000.slot4 10 7 rfl,MixedBatch40M1S08R2P0000.slot5 10 7 rfl]
private theorem full10 : unionBits (slots10.map Entry.mask)=2^8-1 := by decide
private def slots11 : List (Entry 8 MixedBatch40M1S08Cols.rows 11 2 false) := [MixedBatch40M1S08R2P0000.slot2 11 2 rfl,MixedBatch40M1S08R2P0000.slot3 11 2 rfl,MixedBatch40M1S08R2P0000.slot4 11 2 rfl,MixedBatch40M1S08R2P0000.slot5 11 2 rfl]
private theorem full11 : unionBits (slots11.map Entry.mask)=2^8-1 := by decide
private def slots12 : List (Entry 8 MixedBatch40M1S08Cols.rows 12 2 false) := [MixedBatch40M1S08R2P0000.slot3 12 11 rfl,MixedBatch40M1S08R2P0000.slot4 12 9 rfl,MixedBatch40M1S08R2P0000.slot5 12 9 rfl,MixedBatch40M1S08R2P0000.slot10 12 7 rfl]
private theorem full12 : unionBits (slots12.map Entry.mask)=2^8-1 := by decide
private def slots13 : List (Entry 8 MixedBatch40M1S08Cols.rows 13 2 false) := [MixedBatch40M1S08R2P0000.slot3 13 6 rfl,MixedBatch40M1S08R2P0000.slot4 13 4 rfl,MixedBatch40M1S08R2P0000.slot5 13 4 rfl,MixedBatch40M1S08R2P0000.slot10 13 2 rfl]
private theorem full13 : unionBits (slots13.map Entry.mask)=2^8-1 := by decide
private def slots14 : List (Entry 8 MixedBatch40M1S08Cols.rows 14 2 false) := [MixedBatch40M1S08R2P0001.slot0 14 0 rfl,MixedBatch40M1S08R2P0001.slot1 14 0 rfl,MixedBatch40M1S08R2P0001.slot2 14 0 rfl,MixedBatch40M1S08R2P0001.slot3 14 0 rfl]
private theorem full14 : unionBits (slots14.map Entry.mask)=2^8-1 := by decide
private def slots15 : List (Entry 8 MixedBatch40M1S08Cols.rows 15 2 false) := [MixedBatch40M1S08R2P0001.slot0 15 3 rfl,MixedBatch40M1S08R2P0001.slot1 15 3 rfl,MixedBatch40M1S08R2P0001.slot2 15 3 rfl,MixedBatch40M1S08R2P0001.slot3 15 3 rfl]
private theorem full15 : unionBits (slots15.map Entry.mask)=2^8-1 := by decide
private def slots16 : List (Entry 8 MixedBatch40M1S08Cols.rows 16 2 false) := [MixedBatch40M1S08R2P0001.slot1 16 10 rfl,MixedBatch40M1S08R2P0001.slot2 16 1 rfl,MixedBatch40M1S08R2P0001.slot3 16 1 rfl,MixedBatch40M1S08R2P0001.slot4 16 0 rfl]
private theorem full16 : unionBits (slots16.map Entry.mask)=2^8-1 := by decide
private def slots17 : List (Entry 8 MixedBatch40M1S08Cols.rows 17 2 false) := [MixedBatch40M1S08R2P0001.slot1 17 14 rfl,MixedBatch40M1S08R2P0001.slot2 17 5 rfl,MixedBatch40M1S08R2P0001.slot3 17 5 rfl,MixedBatch40M1S08R2P0001.slot4 17 3 rfl]
private theorem full17 : unionBits (slots17.map Entry.mask)=2^8-1 := by decide
private def slots18 : List (Entry 8 MixedBatch40M1S08Cols.rows 18 2 false) := [MixedBatch40M1S08R2P0001.slot5 18 0 rfl,MixedBatch40M1S08R2P0001.slot6 18 0 rfl]
private theorem full18 : unionBits (slots18.map Entry.mask)=2^8-1 := by decide
private def slots19 : List (Entry 8 MixedBatch40M1S08Cols.rows 19 2 false) := [MixedBatch40M1S08R2P0001.slot5 19 2 rfl,MixedBatch40M1S08R2P0001.slot6 19 1 rfl]
private theorem full19 : unionBits (slots19.map Entry.mask)=2^8-1 := by decide
private def slots20 : List (Entry 8 MixedBatch40M1S08Cols.rows 20 2 false) := [MixedBatch40M1S08R2P0000.slot7 20 1 rfl,MixedBatch40M1S08R2P0000.slot8 20 10 rfl,MixedBatch40M1S08R2P0000.slot9 20 1 rfl,MixedBatch40M1S08R2P0000.slot11 20 0 rfl]
private theorem full20 : unionBits (slots20.map Entry.mask)=2^8-1 := by decide
private def slots21 : List (Entry 8 MixedBatch40M1S08Cols.rows 21 2 false) := [MixedBatch40M1S08R2P0000.slot7 21 5 rfl,MixedBatch40M1S08R2P0000.slot8 21 14 rfl,MixedBatch40M1S08R2P0000.slot9 21 5 rfl,MixedBatch40M1S08R2P0000.slot11 21 3 rfl]
private theorem full21 : unionBits (slots21.map Entry.mask)=2^8-1 := by decide
private def slots22 : List (Entry 8 MixedBatch40M1S08Cols.rows 22 2 false) := [MixedBatch40M1S08R2P0001.slot0 22 2 rfl,MixedBatch40M1S08R2P0001.slot1 22 2 rfl,MixedBatch40M1S08R2P0001.slot2 22 2 rfl,MixedBatch40M1S08R2P0001.slot3 22 2 rfl]
private theorem full22 : unionBits (slots22.map Entry.mask)=2^8-1 := by decide
private def slots23 : List (Entry 8 MixedBatch40M1S08Cols.rows 23 2 false) := [MixedBatch40M1S08R2P0001.slot0 23 7 rfl,MixedBatch40M1S08R2P0001.slot1 23 7 rfl,MixedBatch40M1S08R2P0001.slot2 23 7 rfl,MixedBatch40M1S08R2P0001.slot3 23 7 rfl]
private theorem full23 : unionBits (slots23.map Entry.mask)=2^8-1 := by decide
private def slots24 : List (Entry 8 MixedBatch40M1S08Cols.rows 24 2 false) := [MixedBatch40M1S08R2P0001.slot7 24 0 rfl,MixedBatch40M1S08R2P0001.slot8 24 0 rfl]
private theorem full24 : unionBits (slots24.map Entry.mask)=2^8-1 := by decide
private def slots25 : List (Entry 8 MixedBatch40M1S08Cols.rows 25 2 false) := [MixedBatch40M1S08R2P0001.slot7 25 3 rfl,MixedBatch40M1S08R2P0001.slot8 25 1 rfl]
private theorem full25 : unionBits (slots25.map Entry.mask)=2^8-1 := by decide
private def slots26 : List (Entry 8 MixedBatch40M1S08Cols.rows 26 2 false) := [MixedBatch40M1S08R2P0001.slot1 26 11 rfl,MixedBatch40M1S08R2P0001.slot2 26 9 rfl,MixedBatch40M1S08R2P0001.slot3 26 9 rfl,MixedBatch40M1S08R2P0001.slot4 26 7 rfl]
private theorem full26 : unionBits (slots26.map Entry.mask)=2^8-1 := by decide
private def slots27 : List (Entry 8 MixedBatch40M1S08Cols.rows 27 2 false) := [MixedBatch40M1S08R2P0001.slot1 27 6 rfl,MixedBatch40M1S08R2P0001.slot2 27 4 rfl,MixedBatch40M1S08R2P0001.slot3 27 4 rfl,MixedBatch40M1S08R2P0001.slot4 27 2 rfl]
private theorem full27 : unionBits (slots27.map Entry.mask)=2^8-1 := by decide
private def slots28 : List (Entry 8 MixedBatch40M1S08Cols.rows 28 2 false) := [MixedBatch40M1S08R2P0000.slot6 28 3 rfl,MixedBatch40M1S08R2P0000.slot7 28 3 rfl,MixedBatch40M1S08R2P0000.slot8 28 3 rfl,MixedBatch40M1S08R2P0000.slot9 28 3 rfl]
private theorem full28 : unionBits (slots28.map Entry.mask)=2^8-1 := by decide
private def slots29 : List (Entry 8 MixedBatch40M1S08Cols.rows 29 2 false) := [MixedBatch40M1S08R2P0000.slot6 29 0 rfl,MixedBatch40M1S08R2P0000.slot7 29 0 rfl,MixedBatch40M1S08R2P0000.slot8 29 0 rfl,MixedBatch40M1S08R2P0000.slot9 29 0 rfl]
private theorem full29 : unionBits (slots29.map Entry.mask)=2^8-1 := by decide
theorem charts (i : Fin 8) (s : Fin 30) : Nonempty (Packet false (MixedBatch40M1S08Cols.rows i) s 2) := by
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
end SquareHex.MixedMoves.MixedBatch40M1S08R2
#print axioms SquareHex.MixedMoves.MixedBatch40M1S08R2.charts
