import E04AtomicData
namespace SquareHex.MixedMoves.Marked.NativeWalls.E04
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem read00 : decode (signature fast 0 probes)=(0 : Fin 66) := by decide +kernel
theorem read01 : decode (signature fast 1 probes)=(1 : Fin 66) := by decide +kernel
theorem read02 : decode (signature fast 2 probes)=(2 : Fin 66) := by decide +kernel
theorem read03 : decode (signature fast 3 probes)=(3 : Fin 66) := by decide +kernel
theorem read04 : decode (signature fast 4 probes)=(4 : Fin 66) := by decide +kernel
theorem read05 : decode (signature fast 5 probes)=(5 : Fin 66) := by decide +kernel
end SquareHex.MixedMoves.Marked.NativeWalls.E04
