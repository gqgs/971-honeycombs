import FanSlices
import FanSamplesD

namespace FreeInventory.Variable.Certified
open Real
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem slice30 : checkedSlice s30 s31 .t33 [] [] = true := by decide +kernel
theorem slice31 : checkedSlice s31 s32 .t33 [] [] = true := by decide +kernel
theorem slice32 : checkedSlice s32 s33 .v46 [] [] = true := by decide +kernel
theorem slice33 : checkedSlice s33 s34 .t33 [] [] = true := by decide +kernel
theorem slice34 : checkedSlice s34 s35 .t33 [] [] = true := by decide +kernel
theorem slice35 : checkedSlice s35 s36 .t33 [] [] = true := by decide +kernel
theorem slice36 : checkedSlice s36 s37 .v46 [] [] = true := by decide +kernel
theorem slice37 : checkedSlice s37 s38 .t33 [] [⟨1,2,1,0,0⟩,⟨2,2,0,0,0⟩] = true := by decide +kernel
end
end FreeInventory.Variable.Certified
