import FanSlices
import FanSamplesB
import FanSamplesC

namespace FreeInventory.Variable.Certified
open Real
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem slice10 : checkedSlice s10 s11 .t33 [] [] = true := by decide +kernel
theorem slice11 : checkedSlice s11 s12 .v46 [] [] = true := by decide +kernel
theorem slice12 : checkedSlice s12 s13 .t33 [] [] = true := by decide +kernel
theorem slice13 : checkedSlice s13 s14 .v46 [] [] = true := by decide +kernel
theorem slice14 : checkedSlice s14 s15 .t33 [] [⟨1,2,0,2,0⟩,⟨1,2,1,0,2⟩] = true := by decide +kernel
theorem slice15 : checkedSlice s15 s16 .t33 [⟨1,2,0,2,0⟩,⟨1,2,1,0,2⟩] [] = true := by decide +kernel
theorem slice16 : checkedSlice s16 s17 .t33 [] [] = true := by decide +kernel
theorem slice17 : checkedSlice s17 s18 .v46 [] [] = true := by decide +kernel
theorem slice18 : checkedSlice s18 s19 .t33 [] [] = true := by decide +kernel
theorem slice19 : checkedSlice s19 s20 .t33 [] [] = true := by decide +kernel
end
end FreeInventory.Variable.Certified
