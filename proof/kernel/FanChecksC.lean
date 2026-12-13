import FanSlices
import FanSamplesC
import FanSamplesD

namespace FreeInventory.Variable.Certified
open Real
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem slice20 : checkedSlice s20 s21 .v46 [] [] = true := by decide +kernel
theorem slice21 : checkedSlice s21 s22 .t33 [] [] = true := by decide +kernel
theorem slice22 : checkedSlice s22 s23 .t33 [] [] = true := by decide +kernel
theorem slice23 : checkedSlice s23 s24 .v46 [] [] = true := by decide +kernel
theorem slice24 : checkedSlice s24 s25 .v46 [] [] = true := by decide +kernel
theorem slice25 : checkedSlice s25 s26 .t33 [] [] = true := by decide +kernel
theorem slice26 : checkedSlice s26 s27 .t33 [] [] = true := by decide +kernel
theorem slice27 : checkedSlice s27 s28 .t33 [] [] = true := by decide +kernel
theorem slice28 : checkedSlice s28 s29 .t33 [] [] = true := by decide +kernel
theorem slice29 : checkedSlice s29 s30 .v46 [] [] = true := by decide +kernel
end
end FreeInventory.Variable.Certified
