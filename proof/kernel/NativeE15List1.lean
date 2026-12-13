import NativeE15HeaderData
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def rows1 : List J := (#[8874,8875,12897,13080,20285,20286,20287,20288,20289,20290,20291,20292,20293,20294,20295,20296,20297,20298,20299,20300,20634,20635,20636,20637,20638,20639,20640,20641,20642,20643,20644,20661,20662,20663,20664,20665,20674,20675,20676,20677,20678,20679,20680,20681,20682,20683,20684,20685,20686,20687,20688,20689,21568,21569,21570,21571,21572,21573,21574,21575,21576,21577,21578,21579] : Array J).toList ++ (#[21580,21581,21582,21583,21584,21585,21586,21587,21588,21589,21590,21591,22509,22510,22511,22512,22513,22514,22515,22516,22517,22518,22519,22520,22521,22522,22523,22524,22525,22526,22527,22528,22529,22530,22531,22532] : Array J).toList
theorem increasing1 : (rows1).IsChain (· < ·) := by decide +kernel
theorem length1 : (rows1).length=100 := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
