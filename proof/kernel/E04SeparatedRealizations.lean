import E04RecoveredOwnership

namespace SquareHex.MixedMoves.Marked.NativeWalls.E04
open Set Census Census.Geometry SquareHex.KleinNearest Canonical KleinFans Template Internal MaterialCloud
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 350000

theorem zero_realized : Realized (fun _=>false) := by
  refine ⟨fun _=>rfl,AtomicPhysical.zero_supports WordFour.packets,E04.physical,?_,?_⟩
  · intro x _
    rw [show region (fun _=>false) x=flat '' modeledBody x from AtomicPhysical.whole_model WordFour.packets x]
  · intro x
    rw [unmarked_model WordFour.packets (fun _=>rfl),(AtomicPhysical.atom_recovered x).1,(AtomicPhysical.atom_recovered x).2]
    refine ⟨(model_points_finite true _).image _,?_⟩
    ext B
    constructor
    · rintro (rfl : B=modeledBody x);exact ⟨x,.refl,rfl⟩
    · rintro ⟨y,path,rfl⟩
      have eq:=same_region WordFour.packets (m:=fun _=>false) (fun _=>rfl) path
      change AtomicPhysical.cells x=AtomicPhysical.cells y at eq
      rw [AtomicPhysical.whole_model WordFour.packets x,AtomicPhysical.whole_model WordFour.packets y] at eq
      exact ((image_injective.mpr flat_inj) eq).symm

/-- Pointwise inheritance of full cells and their intrinsic atoms, with cross-component
face intersections, cover and transitivity proved on the combined development. -/
theorem realize_separated {m : Fin 66→Bool} (sym : erasedSymmetric (V:=T) m)
    (localData : ∀ x : A.Label,∃ n : Fin 66→Bool,Realized n ∧ m x.val.1=n x.val.1 ∧
      (∀ y,cluster m x y ↔ cluster n x y) ∧ groupedBody m x=groupedBody n x) : Realized m := by
  have walls : supportedCuts (s:=0) (ok:=valid) m := by
    intro x off p hp
    obtain ⟨n,N,mark,_,eq⟩:=localData x
    exact N.support x (mark.symm.trans off) p (eq.le hp)
  have sections (x : A.Label) (off : m x.val.1=false) :
      region m x∩heldPlane x=(flat '' modeledBody x)∩heldPlane x := by
    obtain ⟨n,N,mark,_,eq⟩:=localData x
    rw [region,eq];exact N.section_eq x (mark.symm.trans off)
  refine ⟨sym,walls,?_,sections,?_⟩
  · refine ⟨?_,physical_cover WordFour.packets _,physical_local_finiteness WordFour.packets sym,?_,
      physical_interiors WordFour.packets sym,?_⟩
    · intro x
      obtain ⟨n,N,_,_,eq⟩:=localData x
      rw [region,eq];exact N.physical.cells x
    · exact fun x y _=>intersections_extreme WordFour.packets sym walls (fun z off=>(sections z off).le) x y
    · exact fun _ _=>PathVertices.extreme_transitive WordFour.packets m 0 WordFour.routes
  · intro x
    obtain ⟨n,N,_,paths,eq⟩:=localData x
    rw [eq,show {y : A.Label | cluster m x y}={y | cluster n x y} from Set.ext paths]
    exact N.per_cell x
end
end SquareHex.MixedMoves.Marked.NativeWalls.E04
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.zero_realized
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.realize_separated
