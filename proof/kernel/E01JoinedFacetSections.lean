import E01JoinedFacetPrelude
namespace SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Variable.Polygon KleinFans Template Internal Canonical Canonical.Carriers
open Canonical.ConvexRegions.ReturnCodes SquareHex.Patch
set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section
abbrev Vec := Canonical.ConvexRegions.ReturnCodes.V
variable {S : Type*} {b : Bool} {T : Table S} {s : S} {ok : Valid b T}
def material (x : FlagLabel T s ok) (v : Vec) := linearPlacement x.val.2 (lift b (T.tag x.val.1) v)
def siteAt (x : FlagLabel T s ok) (v : ModelIndex (shape (T.tag x.val.1))) :=
  (representation.motion x.val.2).toEquiv (prototypePoint _ (length b) v)

def Matches (t : I4) (v : Vec) (p : ModelIndex (shape t)) :=
  0<v.d ∧ ∀ j,v.num j=((v.d:ℤ)*baryCoeffs t p.val j,0)
instance {t : I4} (v : Vec) (p : ModelIndex (shape t)) : Decidable (Matches t v p) := by
  unfold Matches;infer_instance

private theorem material_matches (x : FlagLabel T s ok) {v : Vec} {p : ModelIndex (shape (T.tag x.val.1))}
    (h : Matches _ v p) : material x v=unitLift (siteAt x p) := by
  have val (i : I4) : value b v i=(baryCoeffs (T.tag x.val.1) p.val i:ℝ) := by
    rw [value,h.2 i]
    simp only [zval,Int.cast_mul,Int.cast_natCast,Int.cast_zero,zero_mul,add_zero]
    field_simp [show (v.d:ℝ)≠0 by exact_mod_cast h.1.ne']
  rw [material,siteAt,←motion_lift,site_lift_coordinates]
  exact congrArg (linearPlacement x.val.2) (congrArg (fun c=>combine c (frame b _)) (funext val))

private theorem push_material (x : FlagLabel T s ok) (r : I4) {v u : Vec}
    (h : checked b (code b T x.val.1 r) u v) :
    material ((registered b T s ok).cross x r) u=material x v := by
  let e:=code b T x.val.1 r
  change linearPlacement (x.val.2*element b e) (lift b (T.tag (T.next x.val.1 r)) u)=linearPlacement x.val.2 (lift b (T.tag x.val.1) v)
  rw [compose_ray,←(ok x.val.1 r).2.2.2.1,←(ok x.val.1 r).2.1,apply_checked h]

theorem capture {k : Nat} (P : Points S k) {D : Book k} (ar : D.Correct b)
    {m : S→Bool} {letter : S→I4→Fin 22} (codes : ∀ a r,letter a r=code b T a r)
    (cert : P.Check D T m letter) {x y : FlagLabel T s ok} (path : cluster m x y) (i : Fin (P.size y.val.1)) :
    ∃ j : Fin (P.size x.val.1),material x (D.vec (P.read _ j))=material y (D.vec (P.read _ i)) := by
  induction path with
  | refl=>exact ⟨i,rfl⟩
  | tail _ edge ih=>
    obtain ⟨r,rfl,allow⟩:=edge
    obtain ⟨h,eq⟩:=cert.2 _ r allow i
    obtain ⟨j,prior⟩:=ih ⟨_,h⟩
    refine ⟨j,prior.trans (push_material _ r ?_).symm⟩
    rw [←codes]
    have bound:=eq ▸ (P.read _ ⟨_,h⟩).isLt
    have mv:=ar.2 _ _ bound
    rw [show (⟨_,bound⟩ : Fin k)=_ from Fin.ext eq] at mv
    exact mv

def SectionCheck {k : Nat} (P : Points S k) (D : Book k) (b : Bool) (T : Table S) (m : S→Bool) :=
  (∀ a (p : ModelIndex (shape (T.tag a))),∃ i,Matches _ (D.vec (P.read a i)) p) ∧
  ∀ a,m a=false → ∀ i,let v:=D.vec (P.read a i)
    (0<v.d ∧ positive b (v.num 3)) ∨ ∃ p,Matches (T.tag a) v p
instance [Fintype S] {k : Nat} (P : Points S k) (D : Book k) (T : Table S) (m : S→Bool) :
    Decidable (SectionCheck P D b T m) := by unfold SectionCheck;infer_instance

private theorem facet_eval (x : FlagLabel T s ok) (v : Vec) :
    (atLabel x).form 3 (material x v)=value b v 3 := by
  change Panels.wall b (T.tag x.val.1) 3 ((linearPlacement x.val.2).symm (linearPlacement _ _))=_
  rw [LinearEquiv.symm_apply_apply, lift,Panels.evaluate]
  have n : ∀ t i : I4,Panels.normals t 3 i=if i=3 then 1 else 0 := by decide
  simp [n]

def heldPlane (x : FlagLabel T s ok) := {z : Triple | (atLabel x).form 3 (sectionMap z)=0}

private theorem site_in_model (x : FlagLabel T s ok) (p : ModelIndex (shape (T.tag x.val.1))) :
    siteAt x p∈modeledBody x :=
  subset_convexHull ℝ _ (mem_image_of_mem flat ⟨_,⟨p,rfl⟩,rfl⟩)

theorem retained_section [Fintype S] (packets : ∀ a r,Nonempty (Packet b T a r)) {k : Nat}
    (P : Points S k) {D : Book k} (ar : D.Correct b) {m : S→Bool} {letter : S→I4→Fin 22}
    (codes : ∀ a r,letter a r=code b T a r) (cert : P.Check D T m letter)
    (test : SectionCheck P D b T m) (sym : erasedSymmetric (V:=T) m) (walls : supportedCuts (s:=s) (ok:=ok) m)
    (x : FlagLabel T s ok) (off : m x.val.1=false) :
    region m x∩heldPlane x=(flat '' modeledBody x)∩heldPlane x := by
  let V := {z : Triple | ∃ y : FlagLabel T s ok,cluster m x y ∧ ∃ v,flat (siteAt y v)=z}
  have modsub {y : FlagLabel T s ok} (h : cluster m x y) : modeledBody y⊆groupedBody m x := by
    rw [←physical_atom packets y];exact (atom_subset_group packets m y x).mpr h
  have sub : V⊆region m x := by
    rintro _ ⟨y,path,v,rfl⟩;exact ⟨_,modsub path (site_in_model _ _),rfl⟩
  have hull : convexHull ℝ V=region m x := by
    refine (convexHull_min sub (convex_group packets sym walls x)).antisymm ?_
    rintro _ ⟨p,⟨y,path,hy⟩,rfl⟩
    have h:=chamber_in_model y hy
    apply convexHull_mono (𝕜:=ℝ) (s:=flat '' modeledSites y) (t:=V) _ h
    rintro _ ⟨_,⟨_,⟨v,rfl⟩,rfl⟩,rfl⟩;exact ⟨y,path,v,rfl⟩
  let f:=((atLabel x).form 3).toAffineMap.comp sectionMap
  have nonneg (z) (hz : z∈V) : 0≤f z := by
    obtain ⟨q,hq,rfl⟩:=sub hz
    exact walls x off q hq
  have cutsub : V∩heldPlane x⊆flat '' modeledBody x := by
    rintro _ ⟨⟨y,path,p,rfl⟩,zero⟩
    obtain ⟨i,hi⟩:=test.1 y.val.1 p
    obtain ⟨j,hj⟩:=capture P ar codes cert path i
    have site:=hj.trans (material_matches y hi)
    have eq : value b (D.vec (P.read _ j)) 3=0 := by
      rw [←facet_eval x,site]
      change (atLabel x).form 3 (sectionMap (flat (siteAt y p)))=0 at zero
      rw [section_at,map_smul,smul_eq_mul,mul_eq_zero] at zero
      exact zero.resolve_left (radius_pos _).ne'
    rcases test.2 _ off j with ⟨den,pos⟩|⟨q,hq⟩
    · exact False.elim ((div_pos (pos_sound pos) (by exact_mod_cast den)).ne' eq)
    · have ident:=inject_lift ((material_matches x hq).symm.trans site)
      exact ⟨siteAt x q,site_in_model _ _,congrArg flat ident⟩
  have cv : Convex ℝ (flat '' modeledBody x) := by rw [modeledBody,flat_hull];exact convex_convexHull ..
  apply Subset.antisymm _ (inter_subset_inter_left _ (image_mono (modsub (y:=x) .refl)))
  intro z hz
  refine ⟨?_,hz.2⟩
  have whole : z∈convexHull ℝ V∩{a | f a=0} := ⟨hull.symm ▸ hz.1,hz.2⟩
  rw [zero_face V f nonneg] at whole
  exact convexHull_min cutsub cv whole
end
end SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud.capture
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud.retained_section
