import FanSlices
import FanSamplesA
import FanSamplesB

namespace FreeInventory.Variable.Certified
open Real
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem slice00 : checkedSlice s00 s01 .t33 [⟨3,2,1,0,0⟩,⟨6,0,0,0,0⟩] [] = true := by decide +kernel
theorem slice01 : checkedSlice s01 s02 .v46 [] [] = true := by decide +kernel
theorem slice02 : checkedSlice s02 s03 .t33 [] [] = true := by decide +kernel
theorem slice03 : checkedSlice s03 s04 .u66 [] [] = true := by decide +kernel
theorem slice04 : checkedSlice s04 s05 .t33 [] [] = true := by decide +kernel
theorem slice05 : checkedSlice s05 s06 .u66 [] [] = true := by decide +kernel
theorem slice06 : checkedSlice s06 s07 .t33 [] [] = true := by decide +kernel
theorem slice07 : checkedSlice s07 s08 .t33 [] [] = true := by decide +kernel
theorem slice08 : checkedSlice s08 s09 .t33 [] [] = true := by decide +kernel
theorem slice09 : checkedSlice s09 s10 .t33 [] [] = true := by decide +kernel
end
end FreeInventory.Variable.Certified
