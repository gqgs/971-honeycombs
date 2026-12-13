import FanSlices
import FanSamplesA
import FanSamplesB
import FanSamplesD

namespace FreeInventory.Variable.Certified
open Real
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000

private theorem rot_0_0 : Rotation (angle .t33 s00.t) (1) (1*√(3:ℝ)) := by
  apply coord_rotation .t33 s00.t (s00.inDomain s00_ok) 1
  all_goals first | positivity | norm_num [s00,qp,qd,qlabels,mul_pow, Real.sq_sqrt]
private theorem rot_0_1 : Rotation (angle .u36 s00.t) (1) (1*√(11:ℝ)) := by
  apply coord_rotation .u36 s00.t (s00.inDomain s00_ok) 1
  all_goals first | positivity | norm_num [s00,qp,qd,qlabels,mul_pow, Real.sq_sqrt]
private theorem rot_0_2 : Rotation (angle .u66 s00.t) (5) (1*√(11:ℝ)) := by
  apply coord_rotation .u66 s00.t (s00.inDomain s00_ok) 1
  all_goals first | positivity | norm_num [s00,qp,qd,qlabels,mul_pow, Real.sq_sqrt]
theorem closes_0_32100 : (⟨3,2,1,0,0⟩:Row).angle s00.t = 2*π := by
  apply closes_of_zero_sine s00 s00_ok _ (by decide +kernel)
  have h1 : Rotation (angle .t33 s00.t + angle .t33 s00.t) (-2) (2*√(3:ℝ)) :=
    rotation_add rot_0_0 rot_0_0 (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤3)]) (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤3)])
  have h2 : Rotation ((angle .t33 s00.t + angle .t33 s00.t) + angle .t33 s00.t) (-8) (0) :=
    rotation_add h1 rot_0_0 (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤3)]) (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤3)])
  have h3 : Rotation (((angle .t33 s00.t + angle .t33 s00.t) + angle .t33 s00.t) + angle .u36 s00.t) (-8) (-8*√(11:ℝ)) :=
    rotation_add h2 rot_0_1 (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤11)]) (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤11)])
  have h4 : Rotation ((((angle .t33 s00.t + angle .t33 s00.t) + angle .t33 s00.t) + angle .u36 s00.t) + angle .u36 s00.t) (80) (-16*√(11:ℝ)) :=
    rotation_add h3 rot_0_1 (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤11)]) (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤11)])
  have h5 : Rotation (((((angle .t33 s00.t + angle .t33 s00.t) + angle .t33 s00.t) + angle .u36 s00.t) + angle .u36 s00.t) + angle .u66 s00.t) (576) (0) :=
    rotation_add h4 rot_0_2 (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤11)]) (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤11)])
  have eq : (⟨3,2,1,0,0⟩:Row).angle s00.t = (((((angle .t33 s00.t + angle .t33 s00.t) + angle .t33 s00.t) + angle .u36 s00.t) + angle .u36 s00.t) + angle .u66 s00.t) := by rw [row_angle]; norm_num <;> ring
  rw [eq]; exact zero_of_rotation h5

theorem closes_0_60000 : (⟨6,0,0,0,0⟩:Row).angle s00.t = 2*π := by
  apply closes_of_zero_sine s00 s00_ok _ (by decide +kernel)
  have h1 : Rotation (angle .t33 s00.t + angle .t33 s00.t) (-2) (2*√(3:ℝ)) :=
    rotation_add rot_0_0 rot_0_0 (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤3)]) (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤3)])
  have h2 : Rotation ((angle .t33 s00.t + angle .t33 s00.t) + angle .t33 s00.t) (-8) (0) :=
    rotation_add h1 rot_0_0 (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤3)]) (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤3)])
  have h3 : Rotation (((angle .t33 s00.t + angle .t33 s00.t) + angle .t33 s00.t) + angle .t33 s00.t) (-8) (-8*√(3:ℝ)) :=
    rotation_add h2 rot_0_0 (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤3)]) (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤3)])
  have h4 : Rotation ((((angle .t33 s00.t + angle .t33 s00.t) + angle .t33 s00.t) + angle .t33 s00.t) + angle .t33 s00.t) (16) (-16*√(3:ℝ)) :=
    rotation_add h3 rot_0_0 (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤3)]) (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤3)])
  have h5 : Rotation (((((angle .t33 s00.t + angle .t33 s00.t) + angle .t33 s00.t) + angle .t33 s00.t) + angle .t33 s00.t) + angle .t33 s00.t) (64) (0) :=
    rotation_add h4 rot_0_0 (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤3)]) (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤3)])
  have eq : (⟨6,0,0,0,0⟩:Row).angle s00.t = (((((angle .t33 s00.t + angle .t33 s00.t) + angle .t33 s00.t) + angle .t33 s00.t) + angle .t33 s00.t) + angle .t33 s00.t) := by rw [row_angle]; norm_num <;> ring
  rw [eq]; exact zero_of_rotation h5

private theorem rot_15_0 : Rotation (angle .t33 s15.t) (8) (15) := by
  apply coord_rotation .t33 s15.t (s15.inDomain s15_ok) 9
  all_goals first | positivity | norm_num [s15,qp,qd,qlabels,mul_pow, Real.sq_sqrt]
private theorem rot_15_1 : Rotation (angle .u36 s15.t) (2) (9) := by
  apply coord_rotation .u36 s15.t (s15.inDomain s15_ok) 3
  all_goals first | positivity | norm_num [s15,qp,qd,qlabels,mul_pow, Real.sq_sqrt]
private theorem rot_15_2 : Rotation (angle .u66 s15.t) (4) (3) := by
  apply coord_rotation .u66 s15.t (s15.inDomain s15_ok) 1
  all_goals first | positivity | norm_num [s15,qp,qd,qlabels,mul_pow, Real.sq_sqrt]
private theorem rot_15_3 : Rotation (angle .v46 s15.t) (1) (3) := by
  apply coord_rotation .v46 s15.t (s15.inDomain s15_ok) (3/4)
  all_goals first | positivity | norm_num [s15,qp,qd,qlabels,mul_pow, Real.sq_sqrt]
private theorem rot_15_4 : Rotation (angle .v66 s15.t) (3) (4) := by
  apply coord_rotation .v66 s15.t (s15.inDomain s15_ok) 1
  all_goals first | positivity | norm_num [s15,qp,qd,qlabels,mul_pow, Real.sq_sqrt]
theorem closes_15_00240 : (⟨0,0,2,4,0⟩:Row).angle s15.t = 2*π := by
  apply closes_of_zero_sine s15 s15_ok _ (by decide +kernel)
  have h1 : Rotation (angle .u66 s15.t + angle .u66 s15.t) (7) (24) :=
    rotation_add rot_15_2 rot_15_2 (by ring) (by ring)
  have h2 : Rotation ((angle .u66 s15.t + angle .u66 s15.t) + angle .v46 s15.t) (-65) (45) :=
    rotation_add h1 rot_15_3 (by ring) (by ring)
  have h3 : Rotation (((angle .u66 s15.t + angle .u66 s15.t) + angle .v46 s15.t) + angle .v46 s15.t) (-200) (-150) :=
    rotation_add h2 rot_15_3 (by ring) (by ring)
  have h4 : Rotation ((((angle .u66 s15.t + angle .u66 s15.t) + angle .v46 s15.t) + angle .v46 s15.t) + angle .v46 s15.t) (250) (-750) :=
    rotation_add h3 rot_15_3 (by ring) (by ring)
  have h5 : Rotation (((((angle .u66 s15.t + angle .u66 s15.t) + angle .v46 s15.t) + angle .v46 s15.t) + angle .v46 s15.t) + angle .v46 s15.t) (2500) (0) :=
    rotation_add h4 rot_15_3 (by ring) (by ring)
  have eq : (⟨0,0,2,4,0⟩:Row).angle s15.t = (((((angle .u66 s15.t + angle .u66 s15.t) + angle .v46 s15.t) + angle .v46 s15.t) + angle .v46 s15.t) + angle .v46 s15.t) := by rw [row_angle]; norm_num <;> ring
  rw [eq]; exact zero_of_rotation h5

theorem closes_15_00322 : (⟨0,0,3,2,2⟩:Row).angle s15.t = 2*π := by
  apply closes_of_zero_sine s15 s15_ok _ (by decide +kernel)
  have h1 : Rotation (angle .u66 s15.t + angle .u66 s15.t) (7) (24) :=
    rotation_add rot_15_2 rot_15_2 (by ring) (by ring)
  have h2 : Rotation ((angle .u66 s15.t + angle .u66 s15.t) + angle .u66 s15.t) (-44) (117) :=
    rotation_add h1 rot_15_2 (by ring) (by ring)
  have h3 : Rotation (((angle .u66 s15.t + angle .u66 s15.t) + angle .u66 s15.t) + angle .v46 s15.t) (-395) (-15) :=
    rotation_add h2 rot_15_3 (by ring) (by ring)
  have h4 : Rotation ((((angle .u66 s15.t + angle .u66 s15.t) + angle .u66 s15.t) + angle .v46 s15.t) + angle .v46 s15.t) (-350) (-1200) :=
    rotation_add h3 rot_15_3 (by ring) (by ring)
  have h5 : Rotation (((((angle .u66 s15.t + angle .u66 s15.t) + angle .u66 s15.t) + angle .v46 s15.t) + angle .v46 s15.t) + angle .v66 s15.t) (3750) (-5000) :=
    rotation_add h4 rot_15_4 (by ring) (by ring)
  have h6 : Rotation ((((((angle .u66 s15.t + angle .u66 s15.t) + angle .u66 s15.t) + angle .v46 s15.t) + angle .v46 s15.t) + angle .v66 s15.t) + angle .v66 s15.t) (31250) (0) :=
    rotation_add h5 rot_15_4 (by ring) (by ring)
  have eq : (⟨0,0,3,2,2⟩:Row).angle s15.t = ((((((angle .u66 s15.t + angle .u66 s15.t) + angle .u66 s15.t) + angle .v46 s15.t) + angle .v46 s15.t) + angle .v66 s15.t) + angle .v66 s15.t) := by rw [row_angle]; norm_num <;> ring
  rw [eq]; exact zero_of_rotation h6

theorem closes_15_00404 : (⟨0,0,4,0,4⟩:Row).angle s15.t = 2*π := by
  apply closes_of_zero_sine s15 s15_ok _ (by decide +kernel)
  have h1 : Rotation (angle .u66 s15.t + angle .u66 s15.t) (7) (24) :=
    rotation_add rot_15_2 rot_15_2 (by ring) (by ring)
  have h2 : Rotation ((angle .u66 s15.t + angle .u66 s15.t) + angle .u66 s15.t) (-44) (117) :=
    rotation_add h1 rot_15_2 (by ring) (by ring)
  have h3 : Rotation (((angle .u66 s15.t + angle .u66 s15.t) + angle .u66 s15.t) + angle .u66 s15.t) (-527) (336) :=
    rotation_add h2 rot_15_2 (by ring) (by ring)
  have h4 : Rotation ((((angle .u66 s15.t + angle .u66 s15.t) + angle .u66 s15.t) + angle .u66 s15.t) + angle .v66 s15.t) (-2925) (-1100) :=
    rotation_add h3 rot_15_4 (by ring) (by ring)
  have h5 : Rotation (((((angle .u66 s15.t + angle .u66 s15.t) + angle .u66 s15.t) + angle .u66 s15.t) + angle .v66 s15.t) + angle .v66 s15.t) (-4375) (-15000) :=
    rotation_add h4 rot_15_4 (by ring) (by ring)
  have h6 : Rotation ((((((angle .u66 s15.t + angle .u66 s15.t) + angle .u66 s15.t) + angle .u66 s15.t) + angle .v66 s15.t) + angle .v66 s15.t) + angle .v66 s15.t) (46875) (-62500) :=
    rotation_add h5 rot_15_4 (by ring) (by ring)
  have h7 : Rotation (((((((angle .u66 s15.t + angle .u66 s15.t) + angle .u66 s15.t) + angle .u66 s15.t) + angle .v66 s15.t) + angle .v66 s15.t) + angle .v66 s15.t) + angle .v66 s15.t) (390625) (0) :=
    rotation_add h6 rot_15_4 (by ring) (by ring)
  have eq : (⟨0,0,4,0,4⟩:Row).angle s15.t = (((((((angle .u66 s15.t + angle .u66 s15.t) + angle .u66 s15.t) + angle .u66 s15.t) + angle .v66 s15.t) + angle .v66 s15.t) + angle .v66 s15.t) + angle .v66 s15.t) := by rw [row_angle]; norm_num <;> ring
  rw [eq]; exact zero_of_rotation h7

theorem closes_15_12020 : (⟨1,2,0,2,0⟩:Row).angle s15.t = 2*π := by
  apply closes_of_zero_sine s15 s15_ok _ (by decide +kernel)
  have h1 : Rotation (angle .t33 s15.t + angle .u36 s15.t) (-119) (102) :=
    rotation_add rot_15_0 rot_15_1 (by ring) (by ring)
  have h2 : Rotation ((angle .t33 s15.t + angle .u36 s15.t) + angle .u36 s15.t) (-1156) (-867) :=
    rotation_add h1 rot_15_1 (by ring) (by ring)
  have h3 : Rotation (((angle .t33 s15.t + angle .u36 s15.t) + angle .u36 s15.t) + angle .v46 s15.t) (1445) (-4335) :=
    rotation_add h2 rot_15_3 (by ring) (by ring)
  have h4 : Rotation ((((angle .t33 s15.t + angle .u36 s15.t) + angle .u36 s15.t) + angle .v46 s15.t) + angle .v46 s15.t) (14450) (0) :=
    rotation_add h3 rot_15_3 (by ring) (by ring)
  have eq : (⟨1,2,0,2,0⟩:Row).angle s15.t = ((((angle .t33 s15.t + angle .u36 s15.t) + angle .u36 s15.t) + angle .v46 s15.t) + angle .v46 s15.t) := by rw [row_angle]; norm_num <;> ring
  rw [eq]; exact zero_of_rotation h4

theorem closes_15_12102 : (⟨1,2,1,0,2⟩:Row).angle s15.t = 2*π := by
  apply closes_of_zero_sine s15 s15_ok _ (by decide +kernel)
  have h1 : Rotation (angle .t33 s15.t + angle .u36 s15.t) (-119) (102) :=
    rotation_add rot_15_0 rot_15_1 (by ring) (by ring)
  have h2 : Rotation ((angle .t33 s15.t + angle .u36 s15.t) + angle .u36 s15.t) (-1156) (-867) :=
    rotation_add h1 rot_15_1 (by ring) (by ring)
  have h3 : Rotation (((angle .t33 s15.t + angle .u36 s15.t) + angle .u36 s15.t) + angle .u66 s15.t) (-2023) (-6936) :=
    rotation_add h2 rot_15_2 (by ring) (by ring)
  have h4 : Rotation ((((angle .t33 s15.t + angle .u36 s15.t) + angle .u36 s15.t) + angle .u66 s15.t) + angle .v66 s15.t) (21675) (-28900) :=
    rotation_add h3 rot_15_4 (by ring) (by ring)
  have h5 : Rotation (((((angle .t33 s15.t + angle .u36 s15.t) + angle .u36 s15.t) + angle .u66 s15.t) + angle .v66 s15.t) + angle .v66 s15.t) (180625) (0) :=
    rotation_add h4 rot_15_4 (by ring) (by ring)
  have eq : (⟨1,2,1,0,2⟩:Row).angle s15.t = (((((angle .t33 s15.t + angle .u36 s15.t) + angle .u36 s15.t) + angle .u66 s15.t) + angle .v66 s15.t) + angle .v66 s15.t) := by rw [row_angle]; norm_num <;> ring
  rw [eq]; exact zero_of_rotation h5

private theorem rot_38_0 : Rotation (angle .t33 s38.t) (1) (2*√(2:ℝ)) := by
  apply coord_rotation .t33 s38.t (s38.inDomain s38_ok) 2
  all_goals first | positivity | norm_num [s38,qp,qd,qlabels,mul_pow, Real.sq_sqrt]
private theorem rot_38_1 : Rotation (angle .u36 s38.t) (-1) (2*√(2:ℝ)) := by
  apply coord_rotation .u36 s38.t (s38.inDomain s38_ok) 2
  all_goals first | positivity | norm_num [s38,qp,qd,qlabels,mul_pow, Real.sq_sqrt]
private theorem rot_38_2 : Rotation (angle .u66 s38.t) (1) (2*√(2:ℝ)) := by
  apply coord_rotation .u66 s38.t (s38.inDomain s38_ok) 2
  all_goals first | positivity | norm_num [s38,qp,qd,qlabels,mul_pow, Real.sq_sqrt]
theorem closes_38_12100 : (⟨1,2,1,0,0⟩:Row).angle s38.t = 2*π := by
  apply closes_of_zero_sine s38 s38_ok _ (by decide +kernel)
  have h1 : Rotation (angle .t33 s38.t + angle .u36 s38.t) (-9) (0) :=
    rotation_add rot_38_0 rot_38_1 (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2)]) (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2)])
  have h2 : Rotation ((angle .t33 s38.t + angle .u36 s38.t) + angle .u36 s38.t) (9) (-18*√(2:ℝ)) :=
    rotation_add h1 rot_38_1 (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2)]) (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2)])
  have h3 : Rotation (((angle .t33 s38.t + angle .u36 s38.t) + angle .u36 s38.t) + angle .u66 s38.t) (81) (0) :=
    rotation_add h2 rot_38_2 (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2)]) (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2)])
  have eq : (⟨1,2,1,0,0⟩:Row).angle s38.t = (((angle .t33 s38.t + angle .u36 s38.t) + angle .u36 s38.t) + angle .u66 s38.t) := by rw [row_angle]; norm_num <;> ring
  rw [eq]; exact zero_of_rotation h3

theorem closes_38_22000 : (⟨2,2,0,0,0⟩:Row).angle s38.t = 2*π := by
  apply closes_of_zero_sine s38 s38_ok _ (by decide +kernel)
  have h1 : Rotation (angle .t33 s38.t + angle .t33 s38.t) (-7) (4*√(2:ℝ)) :=
    rotation_add rot_38_0 rot_38_0 (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2)]) (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2)])
  have h2 : Rotation ((angle .t33 s38.t + angle .t33 s38.t) + angle .u36 s38.t) (-9) (-18*√(2:ℝ)) :=
    rotation_add h1 rot_38_1 (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2)]) (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2)])
  have h3 : Rotation (((angle .t33 s38.t + angle .t33 s38.t) + angle .u36 s38.t) + angle .u36 s38.t) (81) (0) :=
    rotation_add h2 rot_38_1 (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2)]) (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2)])
  have eq : (⟨2,2,0,0,0⟩:Row).angle s38.t = (((angle .t33 s38.t + angle .t33 s38.t) + angle .u36 s38.t) + angle .u36 s38.t) := by rw [row_angle]; norm_num <;> ring
  rw [eq]; exact zero_of_rotation h3

end
end FreeInventory.Variable.Certified
