import MixedAtomSupports
import MixedFiniteSymmetries

/-! The entire convex metric atom equals the union of its rank-three residue.
A short segment from the cell center selects one comparison tetrahedron.
Its three radial walls extrapolate to the endpoint. -/
namespace SquareHex.MixedMoves.Internal
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation Census.PieceGluing
open SquareHex.NativeSites SquareHex.RootCodes FreeInventory.Variable.Polygon KleinFans Marked Material Template
noncomputable section

private theorem sum_center {A : Type*} [Fintype A] (f : A→Point) (o : Point) {c : ℝ}
    (pos : 0<c) (eq : (∑ i, unitLift (f i))=c • unitLift o) :
    flat o∈convexHull ℝ (range (flat ∘ f)) := by
  let scale := radius o / c
  have k : 0<scale := div_pos (radius_pos o) pos
  let w (i : A) := scale/radius (f i)
  have aff : ∑ i,w i • sectionMap (flat (f i))=sectionMap (flat o) := by
    calc
      _ = scale • ∑ i,unitLift (f i) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [section_at,smul_smul,show w i*radius (f i)=scale by unfold w; field_simp [(radius_pos _).ne']]
      _ = _ := by rw [eq,smul_smul,section_at,show scale*c=radius o by unfold scale; field_simp [pos.ne']]
  have coord (j : I4) := congrFun aff j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at coord
  have one : ∑ i,w i=1 := by simpa [sectionMap,hom,vec,four] using coord 3
  apply mem_convexHull_of_exists_fintype w (flat ∘ f) (fun i=>(div_pos k (radius_pos _)).le) one (fun i=>mem_range_self i)
  exact Prod.ext (by simpa [sectionMap,hom,vec,four,Function.comp_def,Prod.fst_sum,Prod.snd_sum] using coord 0)
    (Prod.ext (by simpa [sectionMap,hom,vec,four,Function.comp_def,Prod.fst_sum,Prod.snd_sum] using coord 1)
      (by simpa [sectionMap,hom,vec,four,Function.comp_def,Prod.fst_sum,Prod.snd_sum] using coord 2))

variable {S : Type*} {b : Bool} {V : Table S} {s : S} {ok : Valid b V}
local notation "D" => SquareHex.Lift.Record.placed (registered b V s ok) representation (chambers b V)

theorem corners_in_model (x : FlagLabel V s ok) (r : I4) : corner r x∈modeledBody x := by
  classical
  let t := V.tag x.val.1
  let f (i : ↥(codes t r)) := (representation.motion x.val.2).toEquiv (prototypePoint (shape t) (length b)
      ⟨i.val,(material_support t).2.2.2 r |>.1 i.property⟩)
  obtain ⟨a,pos,h⟩ := material_center x.val.2 b t r
  have eq : (∑ i,unitLift (f i))=a • unitLift (corner r x) := by
    change _=a • unitLift ((representation.motion x.val.2).toEquiv (sourcePoint b t r))
    rw [←h,←Finset.sum_attach (s:=codes t r)]
    apply Finset.sum_congr rfl; intro i _
    change unitLift ((representation.motion x.val.2).toEquiv _)=_
    rw [←motion_lift,←Material.lifted]
  apply convexHull_mono (s:=range (flat ∘ f)) _ (sum_center f _ pos eq)
  rintro _ ⟨i,rfl⟩
  exact ⟨_,⟨_,⟨_,rfl⟩,rfl⟩,rfl⟩

theorem chamber_in_model (x : FlagLabel V s ok) : D x⊆modeledBody x := by
  intro p hp
  have h := (domain_label x p).mp hp
  rw [(atLabel x).section_hull] at h
  apply convexHull_min (s:=range (fun j=>Tetra.normalize ((atLabel x).ray j))) _ (convex_convexHull ..) h
  rintro _ ⟨j,rfl⟩
  change Tetra.normalize ((atLabel x).ray j)∈_
  rw [←corner_flat]
  exact corners_in_model x j

private theorem same_center {x y : FlagLabel V s ok} (path : (registered b V s ok).residue 3 x y) :
    corner 3 y=corner 3 x := by
  induction path with
  | refl => rfl
  | tail _ edge ih => obtain ⟨r,ne,rfl⟩ := edge; exact (corner_stay 3 _ r ne).trans ih

theorem physical_atom [Finite S] (packets : ∀ a r,Nonempty (Packet b V a r)) (x : FlagLabel V s ok) :
    atomicBody x=modeledBody x := by
  apply Subset.antisymm
  · rintro p ⟨y,path,inside⟩
    exact same_model path ▸ chamber_in_model y inside
  intro p inside
  let A := registered b V s ok
  let o := corner 3 x
  have off : (atLabel x).form 3 (sectionMap (flat o))≠0 := by
    dsimp [o]; rw [corner_flat,Tetra.at_normalize ((atLabel x).time 3).ne',map_smul,(atLabel x).dual,if_pos rfl]
    exact mul_ne_zero (inv_ne_zero ((atLabel x).time 3).ne') (atLabel x).positive.ne'
  obtain ⟨q⟩ := packets x.val.1 3
  obtain ⟨star⟩ := packet_star x q o (corner_inside 3 x) off
  have op : IsOpenMap flat := ballOpen.isOpenMap_subtype_val.comp coordinateHomeomorph.isOpenMap
  obtain ⟨z,⟨w,hw,id⟩,seg⟩ := mem_closure_iff.mp
    (segment_subset_closure_openSegment (left_mem_segment ℝ (flat o) (flat p)))
    (flat '' star.window) (op _ star.openWindow) ⟨o,star.center,rfl⟩
  obtain ⟨y,hy,wIn⟩ := star.covers w hw
  have path := (A.incident_iff_residue representation (chambers b V) 3 (corner 3) (corner_inside 3)
    (corner_stay 3) (corner_away 3) (physical_injective packets) x y).mp (star.incident y hy)
  have center : corner 3 y=o := same_center path
  refine ⟨y,path,(domain_label y p).mpr (((atLabel y).halfspaces _).mpr ?_)⟩
  intro j
  by_cases h : j=3
  · subst j; exact supports_model y (same_model path ▸ inside)
  let l := ((atLabel y).form j).toAffineMap.comp sectionMap
  have zero : l (flat o)=0 := by
    change (atLabel y).form j (sectionMap (flat o))=0
    rw [←center,corner_flat,Tetra.at_normalize ((atLabel y).time 3).ne',map_smul,(atLabel y).dual,if_neg h,smul_zero]
  have positive : 0≤l (flat w) := ((atLabel y).halfspaces _).mp ((domain_label y w).mp wIn) j
  obtain ⟨u,hu,along⟩ := openSegment_eq_image_lineMap ℝ (flat o) (flat p) ▸ seg
  rw [id,←along,l.apply_lineMap,AffineMap.lineMap_apply_ring,zero,mul_zero,zero_add] at positive
  exact nonneg_of_mul_nonneg_right positive hu.1

/-- A measured native body owns this modeled solid exactly when it contains
the solid as a set. The proof identifies the containing piece at a chamber
interior point; cell indices and flag-to-owner assignments are unnecessary. -/
theorem owns_iff {I : Type*} [Finite S] (P : I→PresentedGroup)
    (packets : ∀ a r,Nonempty (Packet b V a r)) (m : S→Bool) (rep : Represents P V s ok m)
    (i : I) (x : FlagLabel V s ok) : modeledBody x∈(P i).pieces ↔ modeledBody x⊆(P i).body := by
  constructor
  · intro hit z hz
    rw [←(P i).union_pieces]
    exact ⟨_,hit,hz⟩
  · intro sub
    obtain ⟨p,inX,privateX⟩ := private_point packets x
    have covered := sub (chamber_in_model x inX)
    rw [←(P i).union_pieces] at covered
    obtain ⟨B,member,hp⟩ := covered
    have bank : B∈modelFamily V s ok := rep.atomic ▸ (show B∈nativeAtoms P from ⟨i,member⟩)
    obtain ⟨y,id⟩ := bank
    change modeledBody y=B at id
    have contains : p∈atomicBody y := by rw [physical_atom packets,id]; exact hp
    obtain ⟨z,path,inZ⟩ := contains
    have eq : modeledBody x=B := by rw [←privateX z inZ,same_model path,id]
    exact eq ▸ member

/-- The actual supplied atom sets of individual native owners determine
the archived erased bit, including both directions at every lifted facet. -/
theorem erased_iff_same_owner {I : Type*} [Finite S] (P : I→PresentedGroup)
    (packets : ∀ a r,Nonempty (Packet b V a r)) (m : S→Bool) (rep : Represents P V s ok m)
    (symmetric : erasedSymmetric (V:=V) m) (support : supportedCuts (b:=b) (s:=s) (ok:=ok) m)
    (x : FlagLabel V s ok) : m x.val.1=true ↔
      sameOwner P (modeledBody x) (modeledBody ((registered b V s ok).cross x 3)) := by
  rw [bit_iff_common packets m symmetric support]
  let y := (registered b V s ok).cross x 3
  constructor
  · rintro ⟨z,h,k⟩
    have bank : groupedBody m z∈bodies P := rep.native ▸ (show groupedBody m z∈groupFamily V s ok m from mem_range_self z)
    obtain ⟨i,id⟩ := bank
    rw [physical_atom packets,←id] at h k
    exact ⟨i,(owns_iff P packets m rep i x).mpr h,(owns_iff P packets m rep i y).mpr k⟩
  · rintro ⟨i,h,k⟩
    have bank : (P i).body∈groupFamily V s ok m := rep.native ▸ (show (P i).body∈bodies P from mem_range_self i)
    obtain ⟨z,id⟩ := bank
    change groupedBody m z=(P i).body at id
    refine ⟨z,?_,?_⟩
    · rw [physical_atom packets,id]; exact (owns_iff P packets m rep i x).mp h
    · rw [physical_atom packets,id]; exact (owns_iff P packets m rep i y).mp k

end
end SquareHex.MixedMoves.Internal
#print axioms SquareHex.MixedMoves.Internal.corners_in_model
#print axioms SquareHex.MixedMoves.Internal.chamber_in_model
#print axioms SquareHex.MixedMoves.Internal.physical_atom
#print axioms SquareHex.MixedMoves.Internal.owns_iff
#print axioms SquareHex.MixedMoves.Internal.erased_iff_same_owner
