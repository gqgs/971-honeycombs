import NativeModelShell
import NativeOrbitCodes

/-! Exact intrinsic metric form of every full-dimensional block recovered
from measured square/hexagonal facets. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section SquareHex.Sweep
open SquareHex.RootCodes
noncomputable section
variable {I : Type*} [Finite I] (C : CellData I)

def rootHeights (r : Fin 3 → R4) : R4 →ₗ[ℝ] Triple :=
  (-lor (r 0)).prod ((-lor (r 1)).prod (-lor (r 2)))

omit [Finite I] in
theorem heights_onto {p : Point} {k : Shape} {r : Fin 3 → R4}
    (rs : ∀ i, r i∈rootsAt C p) (hg : dataGram C r=cast3 (RootCodes.gram k)) :
    Function.Surjective (rootHeights r) := by
  let T := tangentSpace p
  let A := (rootHeights r).comp T.subtype
  have convertRead (z : R4) : readings C r z = (-(1-C.edgeCosh)⁻¹) • (rootHeights r z) := by
    ext <;> simp [readings,rootHeights]
  have inj : Function.Injective A := by
    intro x y hit
    exact Subtype.ext (readings_injective C rs hg x.property y.property (by rw [convertRead,convertRead y]; exact congrArg _ hit))
  have dim : Module.finrank ℝ T=Module.finrank ℝ Triple := by simp [T,tangent_rank,Module.finrank_prod]
  intro h
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).1 inj h
  exact ⟨v.val,hv⟩

theorem read_dir (r : Fin 3 → R4) (Y : R4) (v : RootCodes.Z3) :
    rd (rootHeights r Y) v= -lor Y (put r v) := by
  simp only [rd,put,map_add,map_smul,smul_eq_mul]
  change (-lor (r 0) Y)*_+(-lor (r 1) Y)*_+(-lor (r 2) Y)*_ = _
  rw [lor_comm (r 0) Y,lor_comm (r 1) Y,lor_comm (r 2) Y]; ring

def putMap (r : Fin 3 → R4) : RootCodes.Z3 →+ R4 where
  toFun := put r
  map_zero' := by simp [put]
  map_add' := by intro x y; simp [put,add_smul]; abel

theorem model_code (k : Shape) (r : Fin 3 → R4) (Y : R4) :
    modelSum k r Y=(1/2 : ℝ) • put r (orbitCode k (rootHeights r Y)) := by
  change _=(1/2 : ℝ) • putMap r (∑ z∈posSet k, if 0<rd (rootHeights r Y) z then z else -z)
  rw [map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [read_dir]
  by_cases h : 0< -lor Y (put r v)
  · simp [signTerm,pol,h,putMap]
  · simp [signTerm,pol,h,putMap,put_negate]

private theorem regular_height (k : Shape) (r : Fin 3 → R4) (Y : R4) :
    modelRegular k r Y ↔ validHeight k (rootHeights r Y) := by
  simp [modelRegular,validHeight,posSet,read_dir]

/-- In a measured three-root frame the site lifts of a physical native
block have exactly the doubled standard cube, A2 prism or A3 permutahedron
coordinates. The equality includes all vertices in both directions. -/
theorem physical_orbit {p a : Point} (base : Vertex C a) (inside : flat p∈interior (nativeBody C))
    {r : Fin 3 → R4} (rs : ∀ i, r i∈rootsAt C p) {k : Shape} (hg : dataGram C r=cast3 (RootCodes.gram k)) :
    unitLift '' nearestSet (physicalSites C a) p =
      (fun z => shellOrigin C a p+(1/2 : ℝ) • put r z) '' (↑(modelVertices k) : Set RootCodes.Z3) := by
  rw [shell_model C base inside rs hg,←real_codes]
  ext v; constructor
  · rintro ⟨Y,h,rfl⟩
    exact ⟨_,⟨rootHeights r Y,(regular_height k r Y).mp h,rfl⟩,congrArg (shellOrigin C a p+·) (model_code k r Y).symm⟩
  · rintro ⟨_,⟨h,good,rfl⟩,rfl⟩
    obtain ⟨Y,rfl⟩ := heights_onto C rs hg h
    exact ⟨Y,(regular_height k r Y).mpr good,congrArg (shellOrigin C a p+·) (model_code k r Y)⟩

abbrev ModelIndex (k : Shape) := {z : RootCodes.Z3 // z∈modelVertices k}

/-- A physical solid with the complete vertex metric of the specified
standard solid. Its given Klein body is the full geodesic vertex hull. -/
def MetricSolid (k : Shape) (q : ℝ) (B : Set Triple) :=
  ∃ v : ModelIndex k → Point, Function.Injective v ∧ B=convexHull ℝ (flat '' Set.range v) ∧
    ∀ i j, pairing (v i) (v j)=1+(q-1)/8*(RootCodes.ip (RootCodes.gram k) (i.val-j.val) (i.val-j.val):ℝ)

private theorem distance_diff (p q : Point) :
    lor (unitLift p-unitLift q) (unitLift p-unitLift q)=2-2*pairing p q := by
  simp only [lor_sub_left,map_sub,show ∀ x y, lor (unitLift x) (unitLift y)=pairing x y from lift_pair,pair_self]
  rw [pair_sym q p]; ring

/-- Every full block of the physical subdivision, at any native edge
length, realizes one of the three complete model distance matrices. -/
theorem block_shape {a : Point} (base : Vertex C a) {B : Set Triple} (member : B∈fullBlocks C a) :
    ∃ k : Shape, MetricSolid k C.edgeCosh B := by
  classical
  obtain ⟨full,p,strict,rfl⟩ := member
  have inside : flat p∈interior (nativeBody C) := by
    let U := ⋂ i, {x | affineRow (C.rows i) x<0}
    exact mem_interior.mpr ⟨U,fun _ h j => (mem_iInter.mp h j).le,
      isOpen_iInter_of_finite (fun i => isOpen_lt (affineRow (C.rows i)).continuous_of_finiteDimensional continuous_const),
      mem_iInter.mpr strict⟩
  obtain ⟨k,r,rs,hg⟩ := full_simple_frame C base (interior_subset inside) full
  have eq := physical_orbit C base inside rs hg
  let S := nearestSet (physicalSites C a) p
  have chooseV (i : ModelIndex k) : ∃ v∈S, unitLift v=shellOrigin C a p+(1/2 : ℝ) • put r i.val := by
    change _ ∈ unitLift '' nearestSet (physicalSites C a) p
    rw [eq]
    exact ⟨i.val,i.property,rfl⟩
  choose v near lift using chooseV
  have all : range v=S := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i,rfl⟩; exact near i
    · intro y hy
      obtain ⟨z,hz,e⟩ := eq ▸ (show unitLift y∈unitLift '' S from ⟨y,hy,rfl⟩)
      exact ⟨⟨z,hz⟩,unitLift_inj ((lift ⟨z,hz⟩).trans e)⟩
  refine ⟨k,v,?_,by rw [all]; rfl,?_⟩
  · intro i j same
    have h := (lift i).symm.trans ((congrArg unitLift same).trans (lift j))
    have u := add_left_cancel h
    exact Subtype.ext (put_inj C rs hg ((smul_right_injective R4 (by norm_num : (1/2:ℝ)≠0)) u))
  · intro i j
    let d := i.val-j.val
    have diff : unitLift (v i)-unitLift (v j)=(1/2 : ℝ) • put r d := by
      rw [lift,lift,add_sub_add_left_eq_sub,←smul_sub]
      exact congrArg ((1/2 : ℝ) • ·) ((putMap r).map_sub i.val j.val).symm
    have n := distance_diff (v i) (v j)
    rw [diff,lor_smul_left,map_smul,smul_eq_mul] at n
    have val := cart_put C rs hg d d
    unfold cart at val
    field_simp [edge_gap C (rs 0)] at val
    change pairing (v i) (v j)=1+(C.edgeCosh-1)/8*(RootCodes.ip _ d d:ℝ)
    linarith only [n,val]

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.physical_orbit
#print axioms SquareHex.NativeSites.block_shape
