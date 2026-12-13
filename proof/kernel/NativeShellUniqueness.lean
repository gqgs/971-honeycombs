import NativeGroupingRoots

/-! A full future-unit cospherical shell cannot be translated in
Lorentz vector space to another future-unit shell. Apply this to two
actual junctions with the same signed root set. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section SquareHex.RootCodes
noncomputable section

private theorem positive_pair (p q : Point) : 0<pairing p q :=
  div_pos (ChamberNearest.Klein.mixedPositive _ _) (mul_pos (radius_pos _) (radius_pos _))

theorem shell_no_translation {S : Set Point} {p o : Point} {d : R4} (base : o∈S)
    (span : Submodule.span ℝ (unitLift '' S)=⊤)
    (eq : ∀ x∈S, pairing p x=pairing p o)
    (lifted : ∀ x∈S, ∃ y, d+unitLift x=unitLift y) : d=0 := by
  let b := pairing p o
  let P := unitLift p
  let t := -(lor d d)/(2*b)
  have bp : 0<b := positive_pair p o
  have unit (x : Point) : lor (unitLift x) (unitLift x)=1 := (lift_pair _ _).trans (pair_self _)
  have val (x) (hx : x∈S) : lor d (unitLift x)=t*b := by
    obtain ⟨y,id⟩ := lifted x hx
    have n := unit y
    rw [←id,lor_add_left,map_add,map_add,lor_comm (unitLift x) d,unit] at n
    dsimp [t]; field_simp [bp.ne']; linarith only [n]
  have same : lor d=t • lor P := by
    apply LinearMap.ext_on span
    rintro _ ⟨x,hx,rfl⟩
    change lor d (unitLift x)=t*lor (unitLift p) (unitLift x)
    rw [val x hx,show lor (unitLift p) (unitLift x)=pairing p x from lift_pair _ _,eq x hx]
  have sd (z : R4) : lor d z=t*lor P z := DFunLike.congr_fun same z
  have pp : lor P P=1 := unit p
  have orth : lor (d-t • P) P=0 := by rw [lor_sub_left,lor_smul_left,sd P,sub_self]
  have null : lor (d-t • P) (d-t • P)=0 := by rw [lor_sub_left,lor_smul_left,sd (d-t • P),sub_self]
  have prop := sub_eq_zero.mp (null_tangent p orth null)
  have dt : lor d d=t*t := by rw [prop,lor_smul_left,map_smul,smul_eq_mul,pp,mul_one]
  have tb : t*(2*b) = -lor d d := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) bp.ne')
  obtain ⟨y,id⟩ := lifted o base
  have pos : 0<t+b := by
    have v : lor P (unitLift y)=pairing p y := lift_pair _ _
    rw [←id,prop,map_add,map_smul,smul_eq_mul,pp,mul_one] at v
    rw [show lor P (unitLift o)=b from lift_pair p o] at v
    rw [v]; exact positive_pair p y
  have fact : t*(t+2*b)=0 := by linarith only [tb,dt]
  have zero : t=0 := (mul_eq_zero.mp fact).resolve_right (by linarith only [bp,pos])
  simpa only [zero,zero_smul] using prop

theorem strict_inside {I : Type*} [Finite I] (C : CellData I) (x : Triple) :
    x∈interior (nativeBody C) ↔ ∀ i, affineRow (C.rows i) x<0 := by
  have bound := boundary_eq (fun i=>affineRow (C.rows i)) C.strict
  constructor
  · intro h i
    apply (interior_subset h i).lt_of_ne
    intro e
    have edge : x∈boundary (fun i=>affineRow (C.rows i)) := ⟨interior_subset h,i,e⟩
    rw [bound,frontier] at edge
    exact edge.2 h
  · intro strict
    refine mem_interior.mpr ⟨⋂ i,{y | affineRow (C.rows i) y<0},fun _ h i=>(mem_iInter.mp h i).le,
      isOpen_iInter_of_finite (fun i=>isOpen_lt (affineRow (C.rows i)).continuous_of_finiteDimensional continuous_const),
      mem_iInter.mpr strict⟩

variable {I J : Type*} [Finite I] [Finite J] (C : CellData I) (D : CellData J)

/-- All physical nearest sites coincide when the active signed root
sets coincide and the second junction has a full-dimensional block. -/
theorem full_shell_unique {a b p : Point} (ca : Vertex C a) (db : Vertex D b)
    (cin : flat p∈interior (nativeBody C)) (din : flat p∈interior (nativeBody D))
    (full : (interior (dualBlock (physicalSites D b) p)).Nonempty) (roots : rootsAt C p=rootsAt D p) :
    nearestSet (physicalSites C a) p=nearestSet (physicalSites D b) p := by
  obtain ⟨k,r,rs,gr⟩ := full_simple_frame D db (interior_subset din) full
  have sameR (i) : r i∈rootsAt C p := roots.symm ▸ rs i
  have edge : C.edgeCosh=D.edgeCosh := by
    linarith only [direction_norm C (sameR 0).1,direction_norm D (rs 0).1]
  have cg : dataGram C r=cast3 (RootCodes.gram k) := by simpa only [dataGram,cart,edge] using gr
  let S := nearestSet (physicalSites D b) p
  let T := nearestSet (physicalSites C a) p
  have old := physical_orbit D db din rs gr
  have new := physical_orbit C ca cin sameR cg
  let delta0 := shellOrigin C a p-shellOrigin D b p
  have translate : (fun x=>delta0+x) '' (unitLift '' S)=unitLift '' T := by
    change _ '' (unitLift '' nearestSet (physicalSites D b) p)=unitLift '' nearestSet (physicalSites C a) p
    rw [old,new,image_image]
    congr 1
    funext x
    dsimp [delta0]; abel
  have ex : S.Nonempty := by
    by_contra! empty
    change (interior (convexHull ℝ (flat '' S))).Nonempty at full
    simp [empty] at full
  obtain ⟨o,oh⟩ := ex
  have no : delta0=0 := by
    apply shell_no_translation oh (full_lifts_span full)
    · intro v hv
      exact le_antisymm (hv.2 o oh.1) (oh.2 v hv.1)
    · intro v hv
      have h : delta0+unitLift v∈unitLift '' T := translate ▸ (show delta0+unitLift v∈(fun x=>delta0+x) '' (unitLift '' S) from ⟨_,⟨v,hv,rfl⟩,rfl⟩)
      obtain ⟨y,_,e⟩ := h
      exact ⟨y,e.symm⟩
  simp only [no,zero_add,Set.image_id'] at translate
  exact Set.image_injective.mpr unitLift_inj translate.symm

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.shell_no_translation
#print axioms SquareHex.NativeSites.full_shell_unique
