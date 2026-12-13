import NativeCenteredSolids
import NativeHullMotions

namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.RootCodes
noncomputable section

/-- One ambient metric motion carries the entire measured block onto
the explicit centered solid of precisely its measured edge length. -/
theorem block_ambient_shape {I : Type*} [Finite I] (C : CellData I) {a : Point}
    (base : Vertex C a) {B : Set Triple} (member : B∈fullBlocks C a) :
    ∃ k : Shape, ∃ g : Motion, g.toEquiv '' (flat ⁻¹' B)=flat ⁻¹' prototypeBody k C.edgeCosh := by
  classical
  obtain ⟨k,v,_,body,metric⟩ := block_shape C base member
  obtain ⟨i,f,P,face,_⟩ := base
  obtain ⟨g₀,Q,kind,qface⟩ := C.regular i
  have eq := C.length i (Q.vertex 0) (Q.vertex 1) ⟨g₀,Q,kind,qface,rfl,rfl⟩
  have pos := eq ▸ edge_strict Q kind
  obtain ⟨g,aligned⟩ := finite_congruence v (prototypePoint k C.edgeCosh)
    (fun u w=>(metric u w).trans (prototype_metric pos k u w).symm)
  have rangeEq : g.toEquiv '' range v=range (prototypePoint k C.edgeCosh) := by
    rw [←range_comp]
    exact congrArg range (funext aligned)
  refine ⟨k,g,?_⟩
  ext x
  obtain ⟨y,rfl⟩ := g.toEquiv.surjective x
  have h := finite_hull_motion g (finite_range v) y
  rw [rangeEq,←body] at h
  constructor
  · rintro ⟨z,hz,eq⟩
    exact h.mp (g.toEquiv.injective eq ▸ hz)
  · intro hz
    exact ⟨y,h.mpr hz,rfl⟩

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.block_ambient_shape
