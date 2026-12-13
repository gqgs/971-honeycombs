import MixedBatch73M0S04R2P0000
import MixedBatch73M0S04R2P0001
import MixedBatch73M0S04R2P0002
namespace SquareHex.MixedMoves.MixedBatch73M0S04R2
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def slots0 : List (Entry 4 MixedBatch73M0S04Cols.rows 0 2 true) := [MixedBatch73M0S04R2P0000.slot0 0 0 rfl]
private theorem full0 : unionBits (slots0.map Entry.mask)=2^4-1 := by decide
private def slots1 : List (Entry 4 MixedBatch73M0S04Cols.rows 1 2 true) := [MixedBatch73M0S04R2P0000.slot0 1 3 rfl]
private theorem full1 : unionBits (slots1.map Entry.mask)=2^4-1 := by decide
private def slots2 : List (Entry 4 MixedBatch73M0S04Cols.rows 2 2 true) := [MixedBatch73M0S04R2P0000.slot1 2 2 rfl,MixedBatch73M0S04R2P0000.slot2 2 2 rfl,MixedBatch73M0S04R2P0000.slot3 2 2 rfl]
private theorem full2 : unionBits (slots2.map Entry.mask)=2^4-1 := by decide
private def slots3 : List (Entry 4 MixedBatch73M0S04Cols.rows 3 2 true) := [MixedBatch73M0S04R2P0000.slot1 3 7 rfl,MixedBatch73M0S04R2P0000.slot2 3 7 rfl,MixedBatch73M0S04R2P0000.slot3 3 7 rfl]
private theorem full3 : unionBits (slots3.map Entry.mask)=2^4-1 := by decide
private def slots4 : List (Entry 4 MixedBatch73M0S04Cols.rows 4 2 true) := [MixedBatch73M0S04R2P0000.slot4 4 2 rfl]
private theorem full4 : unionBits (slots4.map Entry.mask)=2^4-1 := by decide
private def slots5 : List (Entry 4 MixedBatch73M0S04Cols.rows 5 2 true) := [MixedBatch73M0S04R2P0000.slot0 5 2 rfl]
private theorem full5 : unionBits (slots5.map Entry.mask)=2^4-1 := by decide
private def slots6 : List (Entry 4 MixedBatch73M0S04Cols.rows 6 2 true) := [MixedBatch73M0S04R2P0000.slot0 6 7 rfl]
private theorem full6 : unionBits (slots6.map Entry.mask)=2^4-1 := by decide
private def slots7 : List (Entry 4 MixedBatch73M0S04Cols.rows 7 2 true) := [MixedBatch73M0S04R2P0000.slot5 7 0 rfl]
private theorem full7 : unionBits (slots7.map Entry.mask)=2^4-1 := by decide
private def slots8 : List (Entry 4 MixedBatch73M0S04Cols.rows 8 2 true) := [MixedBatch73M0S04R2P0000.slot5 8 3 rfl]
private theorem full8 : unionBits (slots8.map Entry.mask)=2^4-1 := by decide
private def slots9 : List (Entry 4 MixedBatch73M0S04Cols.rows 9 2 true) := [MixedBatch73M0S04R2P0000.slot2 9 4 rfl,MixedBatch73M0S04R2P0000.slot6 9 2 rfl,MixedBatch73M0S04R2P0000.slot7 9 2 rfl]
private theorem full9 : unionBits (slots9.map Entry.mask)=2^4-1 := by decide
private def slots10 : List (Entry 4 MixedBatch73M0S04Cols.rows 10 2 true) := [MixedBatch73M0S04R2P0000.slot2 10 9 rfl,MixedBatch73M0S04R2P0000.slot6 10 7 rfl,MixedBatch73M0S04R2P0000.slot7 10 7 rfl]
private theorem full10 : unionBits (slots10.map Entry.mask)=2^4-1 := by decide
private def slots11 : List (Entry 4 MixedBatch73M0S04Cols.rows 11 2 true) := [MixedBatch73M0S04R2P0000.slot8 11 2 rfl]
private theorem full11 : unionBits (slots11.map Entry.mask)=2^4-1 := by decide
private def slots12 : List (Entry 4 MixedBatch73M0S04Cols.rows 12 2 true) := [MixedBatch73M0S04R2P0000.slot8 12 7 rfl]
private theorem full12 : unionBits (slots12.map Entry.mask)=2^4-1 := by decide
private def slots13 : List (Entry 4 MixedBatch73M0S04Cols.rows 13 2 true) := [MixedBatch73M0S04R2P0000.slot9 13 2 rfl,MixedBatch73M0S04R2P0000.slot10 13 2 rfl]
private theorem full13 : unionBits (slots13.map Entry.mask)=2^4-1 := by decide
private def slots14 : List (Entry 4 MixedBatch73M0S04Cols.rows 14 2 true) := [MixedBatch73M0S04R2P0000.slot9 14 7 rfl,MixedBatch73M0S04R2P0000.slot10 14 4 rfl]
private theorem full14 : unionBits (slots14.map Entry.mask)=2^4-1 := by decide
private def slots15 : List (Entry 4 MixedBatch73M0S04Cols.rows 15 2 true) := [MixedBatch73M0S04R2P0000.slot1 15 0 rfl,MixedBatch73M0S04R2P0000.slot2 15 0 rfl,MixedBatch73M0S04R2P0000.slot3 15 0 rfl]
private theorem full15 : unionBits (slots15.map Entry.mask)=2^4-1 := by decide
private def slots16 : List (Entry 4 MixedBatch73M0S04Cols.rows 16 2 true) := [MixedBatch73M0S04R2P0000.slot1 16 3 rfl,MixedBatch73M0S04R2P0000.slot2 16 3 rfl,MixedBatch73M0S04R2P0000.slot3 16 3 rfl]
private theorem full16 : unionBits (slots16.map Entry.mask)=2^4-1 := by decide
private def slots17 : List (Entry 4 MixedBatch73M0S04Cols.rows 17 2 true) := [MixedBatch73M0S04R2P0000.slot2 17 1 rfl,MixedBatch73M0S04R2P0000.slot6 17 0 rfl,MixedBatch73M0S04R2P0000.slot7 17 0 rfl]
private theorem full17 : unionBits (slots17.map Entry.mask)=2^4-1 := by decide
private def slots18 : List (Entry 4 MixedBatch73M0S04Cols.rows 18 2 true) := [MixedBatch73M0S04R2P0000.slot2 18 5 rfl,MixedBatch73M0S04R2P0000.slot6 18 3 rfl,MixedBatch73M0S04R2P0000.slot7 18 3 rfl]
private theorem full18 : unionBits (slots18.map Entry.mask)=2^4-1 := by decide
private def slots19 : List (Entry 4 MixedBatch73M0S04Cols.rows 19 2 true) := [MixedBatch73M0S04R2P0000.slot11 19 0 rfl,MixedBatch73M0S04R2P0001.slot0 19 0 rfl,MixedBatch73M0S04R2P0001.slot1 19 0 rfl]
private theorem full19 : unionBits (slots19.map Entry.mask)=2^4-1 := by decide
private def slots20 : List (Entry 4 MixedBatch73M0S04Cols.rows 20 2 true) := [MixedBatch73M0S04R2P0000.slot11 20 3 rfl,MixedBatch73M0S04R2P0001.slot0 20 3 rfl,MixedBatch73M0S04R2P0001.slot1 20 3 rfl]
private theorem full20 : unionBits (slots20.map Entry.mask)=2^4-1 := by decide
private def slots21 : List (Entry 4 MixedBatch73M0S04Cols.rows 21 2 true) := [MixedBatch73M0S04R2P0001.slot0 21 1 rfl,MixedBatch73M0S04R2P0001.slot1 21 5 rfl,MixedBatch73M0S04R2P0001.slot2 21 0 rfl]
private theorem full21 : unionBits (slots21.map Entry.mask)=2^4-1 := by decide
private def slots22 : List (Entry 4 MixedBatch73M0S04Cols.rows 22 2 true) := [MixedBatch73M0S04R2P0001.slot0 22 5 rfl,MixedBatch73M0S04R2P0001.slot1 22 1 rfl,MixedBatch73M0S04R2P0001.slot2 22 3 rfl]
private theorem full22 : unionBits (slots22.map Entry.mask)=2^4-1 := by decide
private def slots23 : List (Entry 4 MixedBatch73M0S04Cols.rows 23 2 true) := [MixedBatch73M0S04R2P0000.slot7 23 5 rfl,MixedBatch73M0S04R2P0001.slot3 23 3 rfl,MixedBatch73M0S04R2P0001.slot4 23 3 rfl,MixedBatch73M0S04R2P0001.slot5 23 3 rfl]
private theorem full23 : unionBits (slots23.map Entry.mask)=2^4-1 := by decide
private def slots24 : List (Entry 4 MixedBatch73M0S04Cols.rows 24 2 true) := [MixedBatch73M0S04R2P0000.slot7 24 1 rfl,MixedBatch73M0S04R2P0001.slot3 24 0 rfl,MixedBatch73M0S04R2P0001.slot4 24 0 rfl,MixedBatch73M0S04R2P0001.slot5 24 0 rfl]
private theorem full24 : unionBits (slots24.map Entry.mask)=2^4-1 := by decide
private def slots25 : List (Entry 4 MixedBatch73M0S04Cols.rows 25 2 true) := [MixedBatch73M0S04R2P0000.slot3 25 5 rfl,MixedBatch73M0S04R2P0001.slot4 25 14 rfl,MixedBatch73M0S04R2P0001.slot5 25 5 rfl,MixedBatch73M0S04R2P0001.slot6 25 3 rfl]
private theorem full25 : unionBits (slots25.map Entry.mask)=2^4-1 := by decide
private def slots26 : List (Entry 4 MixedBatch73M0S04Cols.rows 26 2 true) := [MixedBatch73M0S04R2P0000.slot3 26 1 rfl,MixedBatch73M0S04R2P0001.slot4 26 10 rfl,MixedBatch73M0S04R2P0001.slot5 26 1 rfl,MixedBatch73M0S04R2P0001.slot6 26 0 rfl]
private theorem full26 : unionBits (slots26.map Entry.mask)=2^4-1 := by decide
private def slots27 : List (Entry 4 MixedBatch73M0S04Cols.rows 27 2 true) := [MixedBatch73M0S04R2P0000.slot8 27 0 rfl]
private theorem full27 : unionBits (slots27.map Entry.mask)=2^4-1 := by decide
private def slots28 : List (Entry 4 MixedBatch73M0S04Cols.rows 28 2 true) := [MixedBatch73M0S04R2P0000.slot8 28 3 rfl]
private theorem full28 : unionBits (slots28.map Entry.mask)=2^4-1 := by decide
private def slots29 : List (Entry 4 MixedBatch73M0S04Cols.rows 29 2 true) := [MixedBatch73M0S04R2P0001.slot0 29 12 rfl,MixedBatch73M0S04R2P0001.slot1 29 17 rfl,MixedBatch73M0S04R2P0001.slot7 29 0 rfl]
private theorem full29 : unionBits (slots29.map Entry.mask)=2^4-1 := by decide
private def slots30 : List (Entry 4 MixedBatch73M0S04Cols.rows 30 2 true) := [MixedBatch73M0S04R2P0001.slot0 30 17 rfl,MixedBatch73M0S04R2P0001.slot1 30 12 rfl,MixedBatch73M0S04R2P0001.slot7 30 3 rfl]
private theorem full30 : unionBits (slots30.map Entry.mask)=2^4-1 := by decide
private def slots31 : List (Entry 4 MixedBatch73M0S04Cols.rows 31 2 true) := [MixedBatch73M0S04R2P0001.slot8 31 3 rfl]
private theorem full31 : unionBits (slots31.map Entry.mask)=2^4-1 := by decide
private def slots32 : List (Entry 4 MixedBatch73M0S04Cols.rows 32 2 true) := [MixedBatch73M0S04R2P0001.slot8 32 0 rfl]
private theorem full32 : unionBits (slots32.map Entry.mask)=2^4-1 := by decide
private def slots33 : List (Entry 4 MixedBatch73M0S04Cols.rows 33 2 true) := [MixedBatch73M0S04R2P0000.slot4 33 0 rfl]
private theorem full33 : unionBits (slots33.map Entry.mask)=2^4-1 := by decide
private def slots34 : List (Entry 4 MixedBatch73M0S04Cols.rows 34 2 true) := [MixedBatch73M0S04R2P0000.slot11 34 2 rfl,MixedBatch73M0S04R2P0001.slot0 34 2 rfl,MixedBatch73M0S04R2P0001.slot1 34 2 rfl]
private theorem full34 : unionBits (slots34.map Entry.mask)=2^4-1 := by decide
private def slots35 : List (Entry 4 MixedBatch73M0S04Cols.rows 35 2 true) := [MixedBatch73M0S04R2P0000.slot11 35 7 rfl,MixedBatch73M0S04R2P0001.slot0 35 7 rfl,MixedBatch73M0S04R2P0001.slot1 35 7 rfl]
private theorem full35 : unionBits (slots35.map Entry.mask)=2^4-1 := by decide
private def slots36 : List (Entry 4 MixedBatch73M0S04Cols.rows 36 2 true) := [MixedBatch73M0S04R2P0001.slot9 36 3 rfl,MixedBatch73M0S04R2P0001.slot10 36 3 rfl]
private theorem full36 : unionBits (slots36.map Entry.mask)=2^4-1 := by decide
private def slots37 : List (Entry 4 MixedBatch73M0S04Cols.rows 37 2 true) := [MixedBatch73M0S04R2P0001.slot9 37 0 rfl,MixedBatch73M0S04R2P0001.slot10 37 0 rfl]
private theorem full37 : unionBits (slots37.map Entry.mask)=2^4-1 := by decide
private def slots38 : List (Entry 4 MixedBatch73M0S04Cols.rows 38 2 true) := [MixedBatch73M0S04R2P0001.slot11 38 0 rfl]
private theorem full38 : unionBits (slots38.map Entry.mask)=2^4-1 := by decide
private def slots39 : List (Entry 4 MixedBatch73M0S04Cols.rows 39 2 true) := [MixedBatch73M0S04R2P0000.slot9 39 0 rfl,MixedBatch73M0S04R2P0000.slot10 39 0 rfl]
private theorem full39 : unionBits (slots39.map Entry.mask)=2^4-1 := by decide
private def slots40 : List (Entry 4 MixedBatch73M0S04Cols.rows 40 2 true) := [MixedBatch73M0S04R2P0000.slot9 40 3 rfl,MixedBatch73M0S04R2P0000.slot10 40 1 rfl]
private theorem full40 : unionBits (slots40.map Entry.mask)=2^4-1 := by decide
private def slots41 : List (Entry 4 MixedBatch73M0S04Cols.rows 41 2 true) := [MixedBatch73M0S04R2P0001.slot0 41 4 rfl,MixedBatch73M0S04R2P0001.slot1 41 9 rfl,MixedBatch73M0S04R2P0001.slot2 41 2 rfl]
private theorem full41 : unionBits (slots41.map Entry.mask)=2^4-1 := by decide
private def slots42 : List (Entry 4 MixedBatch73M0S04Cols.rows 42 2 true) := [MixedBatch73M0S04R2P0001.slot0 42 9 rfl,MixedBatch73M0S04R2P0001.slot1 42 4 rfl,MixedBatch73M0S04R2P0001.slot2 42 7 rfl]
private theorem full42 : unionBits (slots42.map Entry.mask)=2^4-1 := by decide
private def slots43 : List (Entry 4 MixedBatch73M0S04Cols.rows 43 2 true) := [MixedBatch73M0S04R2P0001.slot0 43 8 rfl,MixedBatch73M0S04R2P0001.slot1 43 13 rfl,MixedBatch73M0S04R2P0001.slot7 43 2 rfl]
private theorem full43 : unionBits (slots43.map Entry.mask)=2^4-1 := by decide
private def slots44 : List (Entry 4 MixedBatch73M0S04Cols.rows 44 2 true) := [MixedBatch73M0S04R2P0001.slot0 44 13 rfl,MixedBatch73M0S04R2P0001.slot1 44 8 rfl,MixedBatch73M0S04R2P0001.slot7 44 7 rfl]
private theorem full44 : unionBits (slots44.map Entry.mask)=2^4-1 := by decide
private def slots45 : List (Entry 4 MixedBatch73M0S04Cols.rows 45 2 true) := [MixedBatch73M0S04R2P0001.slot10 45 14 rfl,MixedBatch73M0S04R2P0002.slot0 45 3 rfl,MixedBatch73M0S04R2P0002.slot1 45 3 rfl]
private theorem full45 : unionBits (slots45.map Entry.mask)=2^4-1 := by decide
private def slots46 : List (Entry 4 MixedBatch73M0S04Cols.rows 46 2 true) := [MixedBatch73M0S04R2P0001.slot10 46 10 rfl,MixedBatch73M0S04R2P0002.slot0 46 0 rfl,MixedBatch73M0S04R2P0002.slot1 46 0 rfl]
private theorem full46 : unionBits (slots46.map Entry.mask)=2^4-1 := by decide
private def slots47 : List (Entry 4 MixedBatch73M0S04Cols.rows 47 2 true) := [MixedBatch73M0S04R2P0002.slot1 47 5 rfl,MixedBatch73M0S04R2P0002.slot2 47 3 rfl]
private theorem full47 : unionBits (slots47.map Entry.mask)=2^4-1 := by decide
private def slots48 : List (Entry 4 MixedBatch73M0S04Cols.rows 48 2 true) := [MixedBatch73M0S04R2P0002.slot1 48 1 rfl,MixedBatch73M0S04R2P0002.slot2 48 0 rfl]
private theorem full48 : unionBits (slots48.map Entry.mask)=2^4-1 := by decide
private def slots49 : List (Entry 4 MixedBatch73M0S04Cols.rows 49 2 true) := [MixedBatch73M0S04R2P0002.slot3 49 0 rfl,MixedBatch73M0S04R2P0002.slot4 49 0 rfl]
private theorem full49 : unionBits (slots49.map Entry.mask)=2^4-1 := by decide
private def slots50 : List (Entry 4 MixedBatch73M0S04Cols.rows 50 2 true) := [MixedBatch73M0S04R2P0002.slot3 50 3 rfl,MixedBatch73M0S04R2P0002.slot4 50 1 rfl]
private theorem full50 : unionBits (slots50.map Entry.mask)=2^4-1 := by decide
private def slots51 : List (Entry 4 MixedBatch73M0S04Cols.rows 51 2 true) := [MixedBatch73M0S04R2P0000.slot7 51 9 rfl,MixedBatch73M0S04R2P0001.slot3 51 7 rfl,MixedBatch73M0S04R2P0001.slot4 51 7 rfl,MixedBatch73M0S04R2P0001.slot5 51 7 rfl]
private theorem full51 : unionBits (slots51.map Entry.mask)=2^4-1 := by decide
private def slots52 : List (Entry 4 MixedBatch73M0S04Cols.rows 52 2 true) := [MixedBatch73M0S04R2P0000.slot7 52 4 rfl,MixedBatch73M0S04R2P0001.slot3 52 2 rfl,MixedBatch73M0S04R2P0001.slot4 52 2 rfl,MixedBatch73M0S04R2P0001.slot5 52 2 rfl]
private theorem full52 : unionBits (slots52.map Entry.mask)=2^4-1 := by decide
private def slots53 : List (Entry 4 MixedBatch73M0S04Cols.rows 53 2 true) := [MixedBatch73M0S04R2P0001.slot9 53 7 rfl,MixedBatch73M0S04R2P0001.slot10 53 7 rfl]
private theorem full53 : unionBits (slots53.map Entry.mask)=2^4-1 := by decide
private def slots54 : List (Entry 4 MixedBatch73M0S04Cols.rows 54 2 true) := [MixedBatch73M0S04R2P0001.slot9 54 2 rfl,MixedBatch73M0S04R2P0001.slot10 54 2 rfl]
private theorem full54 : unionBits (slots54.map Entry.mask)=2^4-1 := by decide
private def slots55 : List (Entry 4 MixedBatch73M0S04Cols.rows 55 2 true) := [MixedBatch73M0S04R2P0002.slot5 55 0 rfl,MixedBatch73M0S04R2P0002.slot6 55 0 rfl]
private theorem full55 : unionBits (slots55.map Entry.mask)=2^4-1 := by decide
private def slots56 : List (Entry 4 MixedBatch73M0S04Cols.rows 56 2 true) := [MixedBatch73M0S04R2P0000.slot3 56 9 rfl,MixedBatch73M0S04R2P0001.slot4 56 11 rfl,MixedBatch73M0S04R2P0001.slot5 56 9 rfl,MixedBatch73M0S04R2P0001.slot6 56 7 rfl]
private theorem full56 : unionBits (slots56.map Entry.mask)=2^4-1 := by decide
private def slots57 : List (Entry 4 MixedBatch73M0S04Cols.rows 57 2 true) := [MixedBatch73M0S04R2P0000.slot3 57 4 rfl,MixedBatch73M0S04R2P0001.slot4 57 6 rfl,MixedBatch73M0S04R2P0001.slot5 57 4 rfl,MixedBatch73M0S04R2P0001.slot6 57 2 rfl]
private theorem full57 : unionBits (slots57.map Entry.mask)=2^4-1 := by decide
private def slots58 : List (Entry 4 MixedBatch73M0S04Cols.rows 58 2 true) := [MixedBatch73M0S04R2P0001.slot10 58 11 rfl,MixedBatch73M0S04R2P0002.slot0 58 7 rfl,MixedBatch73M0S04R2P0002.slot1 58 7 rfl]
private theorem full58 : unionBits (slots58.map Entry.mask)=2^4-1 := by decide
private def slots59 : List (Entry 4 MixedBatch73M0S04Cols.rows 59 2 true) := [MixedBatch73M0S04R2P0001.slot10 59 6 rfl,MixedBatch73M0S04R2P0002.slot0 59 2 rfl,MixedBatch73M0S04R2P0002.slot1 59 2 rfl]
private theorem full59 : unionBits (slots59.map Entry.mask)=2^4-1 := by decide
private def slots60 : List (Entry 4 MixedBatch73M0S04Cols.rows 60 2 true) := [MixedBatch73M0S04R2P0002.slot5 60 2 rfl,MixedBatch73M0S04R2P0002.slot6 60 1 rfl]
private theorem full60 : unionBits (slots60.map Entry.mask)=2^4-1 := by decide
private def slots61 : List (Entry 4 MixedBatch73M0S04Cols.rows 61 2 true) := [MixedBatch73M0S04R2P0001.slot8 61 7 rfl]
private theorem full61 : unionBits (slots61.map Entry.mask)=2^4-1 := by decide
private def slots62 : List (Entry 4 MixedBatch73M0S04Cols.rows 62 2 true) := [MixedBatch73M0S04R2P0001.slot8 62 2 rfl]
private theorem full62 : unionBits (slots62.map Entry.mask)=2^4-1 := by decide
private def slots63 : List (Entry 4 MixedBatch73M0S04Cols.rows 63 2 true) := [MixedBatch73M0S04R2P0002.slot1 63 9 rfl,MixedBatch73M0S04R2P0002.slot2 63 7 rfl]
private theorem full63 : unionBits (slots63.map Entry.mask)=2^4-1 := by decide
private def slots64 : List (Entry 4 MixedBatch73M0S04Cols.rows 64 2 true) := [MixedBatch73M0S04R2P0002.slot1 64 4 rfl,MixedBatch73M0S04R2P0002.slot2 64 2 rfl]
private theorem full64 : unionBits (slots64.map Entry.mask)=2^4-1 := by decide
private def slots65 : List (Entry 4 MixedBatch73M0S04Cols.rows 65 2 true) := [MixedBatch73M0S04R2P0002.slot7 65 0 rfl]
private theorem full65 : unionBits (slots65.map Entry.mask)=2^4-1 := by decide
theorem charts (i : Fin 4) (s : Fin 66) : Nonempty (Packet true (MixedBatch73M0S04Cols.rows i) s 2) := by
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
  · exact entries_cover slots44 full44 i
  · exact entries_cover slots45 full45 i
  · exact entries_cover slots46 full46 i
  · exact entries_cover slots47 full47 i
  · exact entries_cover slots48 full48 i
  · exact entries_cover slots49 full49 i
  · exact entries_cover slots50 full50 i
  · exact entries_cover slots51 full51 i
  · exact entries_cover slots52 full52 i
  · exact entries_cover slots53 full53 i
  · exact entries_cover slots54 full54 i
  · exact entries_cover slots55 full55 i
  · exact entries_cover slots56 full56 i
  · exact entries_cover slots57 full57 i
  · exact entries_cover slots58 full58 i
  · exact entries_cover slots59 full59 i
  · exact entries_cover slots60 full60 i
  · exact entries_cover slots61 full61 i
  · exact entries_cover slots62 full62 i
  · exact entries_cover slots63 full63 i
  · exact entries_cover slots64 full64 i
  · exact entries_cover slots65 full65 i
end
end SquareHex.MixedMoves.MixedBatch73M0S04R2
#print axioms SquareHex.MixedMoves.MixedBatch73M0S04R2.charts
