import NativeInteriorLifts
import NativeRootStrings

/-! A physical Klein motion acts linearly on future-unit Lorentz lifts.
Four rational unit probes reconstruct its action in the exact chart. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon SquareHex.NativeWall
noncomputable section

def testLift (j : Fin 4) : R4 := if j=3 then four 0 0 0 1 else four (if j=0 then 1/3 else 0) (if j=1 then 1/3 else 0) (if j=2 then 1/3 else 0) (4/3)
private theorem probe_exists (j : Fin 4) : physicalLift (testLift j) := by
  apply of_time <;> fin_cases j <;> simp +decide [testLift,lor,evalRow,linear,weight,four,Fin.sum_univ_four] <;> norm_num

def testPoint (j : Fin 4) : Point := (probe_exists j).choose
private theorem test_point (j : Fin 4) : unitLift (testPoint j)=testLift j := (probe_exists j).choose_spec.symm

private def reconstruct : R4 →ₗ[ℝ] R4 := LinearMap.pi (fun j=>
  if j=3 then LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4=>ℝ) 3 else
    (4/7:ℝ) • LinearMap.proj 3-(3/7:ℝ) • LinearMap.proj j)

private theorem reconstructs (v : R4) : reconstruct (fun j=>lor (testLift j) v)=v := by
  funext j; fin_cases j <;> simp +decide [reconstruct,testLift,lor,evalRow,linear,Fin.sum_univ_four,weight,four] <;> ring

def motionLift (g : Motion) : R4 →ₗ[ℝ] R4 :=
  reconstruct.comp (LinearMap.pi (fun j=>lor (unitLift (g.inv.toEquiv (testPoint j)))))

theorem motion_lift (g : Motion) (p : Point) : motionLift g (unitLift p)=unitLift (g.toEquiv p) := by
  rw [←reconstructs (unitLift (g.toEquiv p))]
  apply congrArg reconstruct
  funext j
  change lor (unitLift (g.inv.toEquiv (testPoint j))) (unitLift p)=lor (testLift j) (unitLift (g.toEquiv p))
  rw [←test_point]
  change Projective.form _ _=Projective.form _ _
  rw [lift_pair,lift_pair,←pairing_motion g (g.inv.toEquiv _) p]
  simp [Motion.inv]

theorem motion_delta (g : Motion) (x y : Point) :
    motionLift g (delta x y)=delta (g.toEquiv x) (g.toEquiv y) := by
  simp [delta,motion_lift]

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.motion_lift
