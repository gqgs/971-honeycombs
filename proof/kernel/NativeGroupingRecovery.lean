import NativeShellUniqueness
import NativeAmbientShapes

/-! Exact reverse subdivision of a finite face-to-face grouping of
cospherical atoms with whole exterior facets. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section SquareHex.RootCodes
noncomputable section
variable {I A : Type*} {J : A → Type*} [Finite I] [Finite A] [∀ a, Finite (J a)]
variable (C : CellData I) (D : (a : A) → CellData (J a))

def Cospherical {L : Type*} (E : CellData L) := ∃ c : Point, ∀ u v, Vertex E u → Vertex E v → pairing c u=pairing c v

theorem vertex_exists : ∃ a, Vertex C a := by
  let p := kleinEquiv.symm ⟨C.interiorPoint,C.inBall (fun i=>(C.strict i).le)⟩
  obtain ⟨i,_,_,_,_⟩ := affine_pencil_contact C (p:=p) (fun i=>(C.strict i).le)
    (AffineMap.const ℝ Triple (0:ℝ)) (AffineMap.const ℝ Triple (0:ℝ)) rfl rfl
  obtain ⟨f,P,k,face⟩ := C.regular i
  exact ⟨P.vertex 0,(edge_vertices (C:=C) (show Edge C (P.vertex 0) (P.vertex 1) from ⟨i,f,P,k,face,rfl,rfl⟩)).1⟩

/-- The supplied cells are actual measured bodies. Their finite union,
face contacts and ownership of exterior facets enter as hypotheses.
Their original sites, walls, arrangements and recovered blocks do not. -/
theorem recover_grouping {a : Point} (base : Vertex C a) (G : Grouping C D)
    (sphere : ∀ j, Cospherical (D j)) :
    fullBlocks C a=range (fun j=>nativeBody (D j)) := by
  classical
  have each (j : A) : nativeBody (D j)∈fullBlocks C a := by
    obtain ⟨b,hb⟩ := vertex_exists (D j)
    obtain ⟨c,eq⟩ := sphere j
    have fix := cospherical_fixed (D j) hb (c:=c) (fun v hv=>eq v b hv hb)
    have mem : nativeBody (D j)∈fullBlocks (D j) b := fix.symm ▸ (mem_singleton _)
    obtain ⟨full,p,strict,body⟩ := mem
    have inside := (strict_inside (D j) _).mpr strict
    have cin := interior_mono (part_subset C D G j) inside
    have same := full_shell_unique C (D j) base hb cin inside (body ▸ full)
      (grouping_roots C D G j (interior_subset inside))
    exact ⟨full,p,(strict_inside C _).mp cin,body.trans (congrArg (fun t=>convexHull ℝ (flat '' t)) same.symm)⟩
  apply Set.Subset.antisymm
  · intro B hb
    obtain ⟨x,hx⟩ := hb.1
    have inside : x∈nativeBody C := full_dual_cover C base ▸ mem_sUnion_of_mem (interior_subset hx) hb
    obtain ⟨j,hj⟩ := mem_iUnion.mp (G.cover.symm ▸ inside)
    have full := (each j).1
    have dense := (nativeConvex (D j)).closure_interior_eq_closure_of_nonempty_interior full
    have cl : x∈closure (interior (nativeBody (D j))) := dense.symm ▸ subset_closure hj
    obtain ⟨y,yb,yj⟩ := mem_closure_iff.mp cl _ isOpen_interior hx
    by_cases e : B=nativeBody (D j)
    · exact ⟨j,e.symm⟩
    · exact ((Set.disjoint_left.mp (full_dual_faces C base hb (each j) e).1) yb yj).elim
  · rintro _ ⟨j,rfl⟩; exact each j

omit [Finite I] in
theorem model_cospherical {k : Shape} {q : ℝ} (size : 1<q) (solid : MetricSolid k q (nativeBody C)) :
    Cospherical C := by
  classical
  obtain ⟨v,_,body,metric⟩ := solid
  obtain ⟨g,hg⟩ := finite_congruence (prototypePoint k q) v
    (fun i j=>(prototype_metric size k i j).trans (metric i j).symm)
  have id (i : ModelIndex k) : pairing origin (prototypePoint k q i)=commonTime k q := by
    rw [←lift_pair,prototype_lift]
    simp [unitLift,radius,origin,V.dot,Projective.form,hom,prototypeLift,four,weight,Fin.sum_univ_four]
  have each (x : Point) (hx : Vertex C x) : pairing (g.toEquiv origin) x=commonTime k q := by
    have e := native_vertex_extreme C hx
    rw [body] at e
    obtain ⟨_,⟨i,rfl⟩,eq⟩ := extremePoints_convexHull_subset e
    rw [←flat_inj eq,←hg,pairing_motion]; exact id i
  exact ⟨g.toEquiv origin,fun x y hx hy=>(each x hx).trans (each y hy).symm⟩

/-- In particular the measured cube, regular-faced hexagonal prism and
truncated-octahedron groupings recover their supplied bodies exactly. -/
theorem recover_model_grouping {a : Point} (base : Vertex C a) (G : Grouping C D)
    (models : ∀ j, ∃ k q, 1<q ∧ MetricSolid k q (nativeBody (D j))) :
    fullBlocks C a=range (fun j=>nativeBody (D j)) := by
  apply recover_grouping C D base G
  intro j
  obtain ⟨k,q,sz,shape⟩ := models j
  exact model_cospherical (D j) sz shape

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.recover_grouping
#print axioms SquareHex.NativeSites.model_cospherical
#print axioms SquareHex.NativeSites.recover_model_grouping
