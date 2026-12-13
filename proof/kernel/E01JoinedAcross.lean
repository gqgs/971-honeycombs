import E01JoinedCells
namespace SquareHex.MixedMoves.Marked.NativeWalls.Prototypes
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Variable.Polygon KleinFans Template Internal Canonical Canonical.Carriers MaterialCloud
open Canonical.ConvexRegions.ReturnCodes
set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section
def materialCode (t : I4) (v : ModelIndex (shape t)) : Vec := ⟨1,fun i=>(baryCoeffs t v.val i,0)⟩
private theorem modelLift (b : Bool) (t : I4) (v : ModelIndex (shape t)) :
    lift b t (materialCode t v)=unitLift (prototypePoint _ (length b) v) := by
  rw [site_lift_coordinates]
  unfold lift
  congr 1
  funext i
  simp [value,materialCode,zval]

theorem across_codes : ∀ b (t u : I4) (e : Fin 22),(reads b e).src=t → (reads b e).dst=u →
    (reads b e).rank=3 → ∀ i : Fin (N t),∃ j : Fin (N u),
      checked b e (materialCode u (idx u j)) (materialCode t (idx t i)) := by decide +kernel

variable {S : Type*} {b : Bool} {T : Table S} {s : S} {ok : Valid b T}
theorem face_across (x : FlagLabel T s ok) :
    (flat '' modeledBody x)∩heldPlane x⊆flat '' modeledBody ((registered b T s ok).cross x 3) := by
  let y:=(registered b T s ok).cross x 3
  let t:=T.tag x.val.1
  let u:=T.tag (T.next x.val.1 3)
  let e:=code b T x.val.1 3
  rw [vertex_hull,modeledBody,flat_hull]
  apply convexHull_min _ (convex_convexHull ..)
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  obtain ⟨j,mv⟩:=across_codes b t u e (ok _ _).2.1 (ok _ _).2.2.2.1 (ok _ _).2.2.1 i
  have same : siteAt x (idx t i)=siteAt y (idx u j) := by
    apply inject_lift
    rw [siteAt,siteAt,←motion_lift,←motion_lift,←modelLift,←modelLift]
    change linearPlacement x.val.2 (lift b t _)=linearPlacement (x.val.2*element b e) (lift b u _)
    rw [compose_ray]
    apply congrArg (linearPlacement x.val.2)
    have eq:=apply_checked mv
    rw [(ok x.val.1 3).2.1,(ok x.val.1 3).2.2.2.1] at eq
    exact eq.symm
  change flat (siteAt x (idx t (slot t i.val)))∈convexHull ℝ (flat '' modeledSites y)
  rw [slot_fixed,same]
  exact subset_convexHull ℝ _ (mem_image_of_mem flat ⟨_,⟨idx u j,rfl⟩,rfl⟩)
end
end SquareHex.MixedMoves.Marked.NativeWalls.Prototypes
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.Prototypes.across_codes
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.Prototypes.face_across
