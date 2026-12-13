import NativeBlockShapes
import FiniteKleinCongruence
import GeometricMotionFaces

/-! Finite Klein hulls, nearest-site supports and their transported
whole bodies for an arbitrary ambient hyperbolic isometry. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section SquareHex.RootCodes
noncomputable section

private theorem coeff_dot (f : Triple →L[ℝ] ℝ) (p : Point) :
    f (flat p)=(V.mk (f (1,0,0)) (f (0,1,0)) (f (0,0,1))).dot p.val := by
  have e : flat p=p.val.x • (1,0,0)+p.val.y • (0,1,0)+p.val.z • (0,0,1) := by
    ext <;> simp [flat,xyz]
  rw [e,map_add,map_add,map_smul,map_smul,map_smul]
  simp [V.dot,mul_comm]

private theorem hull_forward (g : Motion) {S : Set Point} (fin : S.Finite) {x : Point}
    (h : flat x∈convexHull ℝ (flat '' S)) : flat (g.toEquiv x)∈convexHull ℝ (flat '' (g.toEquiv '' S)) := by
  by_contra out
  obtain ⟨f,b,left,right⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (((fin.image _).image _).isCompact_convexHull.isClosed) out
  let n := V.mk (f (1,0,0)) (f (0,1,0)) (f (0,0,1))
  obtain ⟨m,c,weak,on⟩ := MetricHalfspace.affine_transport g.inv n (g.toEquiv x)
  let l := affineRow (four m.x m.y m.z 0)
  have dot_l (v : Point) : l (flat v)=m.dot v.val := by simp [l,affineRow,four,flat,xyz,V.dot]
  have atX : l (flat x)=c := by
    simpa only [dot_l,Motion.inv,Equiv.symm_apply_apply] using (on (g.toEquiv x)).mp rfl
  have side : flat '' S ⊆ {y | l y<c} := by
    rintro _ ⟨s,hs,rfl⟩
    have lt := (left _ (subset_convexHull ℝ _ (mem_image_of_mem flat (mem_image_of_mem g.toEquiv hs)))).trans right
    simp only [coeff_dot] at lt
    change n.dot (g.toEquiv s).val<n.dot (g.toEquiv x).val at lt
    have le := (weak (g.toEquiv s)).mp lt.le
    have ne := (on (g.toEquiv s)).not.mp lt.ne
    simpa only [dot_l,Motion.inv,Equiv.symm_apply_apply,mem_setOf_eq] using lt_of_le_of_ne le ne
  exact (lt_irrefl c) (atX ▸ (convexHull_min side ((convex_Iio c).affine_preimage l) h))

theorem finite_hull_motion (g : Motion) {S : Set Point} (fin : S.Finite) (x : Point) :
    flat x∈convexHull ℝ (flat '' S) ↔ flat (g.toEquiv x)∈convexHull ℝ (flat '' (g.toEquiv '' S)) := by
  refine ⟨hull_forward g fin,?_⟩
  intro h
  simpa only [Motion.inv,Equiv.symm_apply_apply,Equiv.symm_image_image] using hull_forward g.inv (fin.image _) h

theorem nearest_motion (g : Motion) (S : Set Point) (p : Point) :
    g.toEquiv '' nearestSet S p=nearestSet (g.toEquiv '' S) (g.toEquiv p) := by
  ext x; constructor
  · rintro ⟨v,h,rfl⟩
    refine ⟨mem_image_of_mem _ h.1,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    simpa only [pairing_motion] using h.2 z hz
  · rintro ⟨⟨v,hv,rfl⟩,near⟩
    refine ⟨v,⟨hv,fun z hz=>?_⟩,rfl⟩
    simpa only [pairing_motion] using near (g.toEquiv z) (mem_image_of_mem _ hz)

theorem dual_motion (g : Motion) {S : Set Point} (fin : S.Finite) (x p : Point) :
    flat x∈dualBlock S p ↔ flat (g.toEquiv x)∈dualBlock (g.toEquiv '' S) (g.toEquiv p) := by
  unfold dualBlock; rw [←nearest_motion]
  exact finite_hull_motion g (fin.subset (fun _ h=>h.1)) x

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.finite_hull_motion
#print axioms SquareHex.NativeSites.dual_motion
