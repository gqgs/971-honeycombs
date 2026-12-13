import CanonicalMixedNativeOrbitStates

/-! Three retained physical corners and the outward side recognize the actual
transition isometry. At a material face the vertex-to-face-center distance
recovers the square/hexagon distinction before consulting the move table. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal Marked FreeInventory.Variable.Polygon
noncomputable section

def chamber (b : Bool) (x : Frame) := physicalTetra b x.1 x.2
def advance (b : Bool) (x : Frame) (e : Fin 22) : Frame := ((reads b e).dst,x.2*element b e)

theorem scaled_corner (b : Bool) (x : Frame) (j : I4) : ∃ a : ℝ,0<a ∧
    (chamber b x).ray j=a • unitLift (pointAt b x j) := by
  obtain ⟨a,pos,eq⟩ := source_scale b x.1 j
  refine ⟨a,pos,?_⟩
  change linearPlacement x.2 (Panels.ray b x.1 j)=_
  rw [eq,map_smul]
  exact congrArg (a • ·) (motion_lift (representation.motion x.2) _)

def GeometricSeam (b : Bool) (r : I4) (x y : Frame) :=
  (∀ j,j≠r → pointAt b y j=pointAt b x j) ∧ (chamber b x).form r (unitLift (pointAt b y r))<0

theorem model_seam (b : Bool) (x : Frame) (e : Fin 22) (src : (reads b e).src=x.1) :
    GeometricSeam b (reads b e).rank x (advance b x e) := by
  let r := (reads b e).rank
  let y := advance b x e
  have across : (chamber b x).Across (chamber b y) r := by
    constructor
    · intro j ne
      change linearPlacement (x.2*element b e) (Panels.ray b (reads b e).dst j)=linearPlacement x.2 (Panels.ray b x.1 j)
      rw [compose_ray,←src]
      exact congrArg (linearPlacement x.2) (Panels.shared_rays b e j ne)
    · change Panels.wall b x.1 r ((linearPlacement x.2).symm
        (linearPlacement (x.2*element b e) (Panels.ray b (reads b e).dst r)))<0
      rw [compose_ray,LinearEquiv.symm_apply_apply,←src]
      exact Panels.opposite_ray b e
  constructor
  · intro j ne
    obtain ⟨a,ha,eq⟩ := scaled_corner b x j
    obtain ⟨c,hc,ey⟩ := scaled_corner b y j
    apply flat_inj
    rw [←normalized_lift _ hc,←ey,across.share j ne,eq,normalized_lift _ ha]
  · obtain ⟨a,ha,eq⟩ := scaled_corner b y r
    have neg := across.other
    rw [eq,map_smul,smul_eq_mul] at neg
    exact neg_of_mul_neg_right neg ha.le

theorem corner_distance (b : Bool) (t : I4) :
    pairing (sourcePoint b t 0) (sourcePoint b t 2)^2=(if t=1 then 2*length b-1 else length b) := by
  let q := length b
  let m : ℝ := if t=1 then 2 else 1
  let o := frame b t 0
  let v := frame b t 1
  let w := frame b t 2
  have raw : ∀ u : I4,
      distCode (shape u) (siteCode u 0) (siteCode u 1)=8 ∧
      distCode (shape u) (siteCode u 0) (siteCode u 2)=8 ∧
      distCode (shape u) (siteCode u 1) (siteCode u 2)=(if u=1 then 24 else 16) := by decide
  have gram (i j : I4) : lor (frame b t i) (frame b t j)=1+(q-1)/8*(distCode (shape t) (siteCode t i) (siteCode t j):ℝ) :=
    (lift_pair _ _).trans (prototype_metric (edge_positive b) _ _ _)
  have oo : lor o o=1 := (lift_pair _ _).trans (pair_self _)
  have vv : lor v v=1 := (lift_pair _ _).trans (pair_self _)
  have ww : lor w w=1 := (lift_pair _ _).trans (pair_self _)
  have ov : lor o v=q := by rw [gram,(raw t).1]; push_cast; ring
  have ow : lor o w=q := by rw [gram,(raw t).2.1]; push_cast; ring
  have vw : lor v w=q+m*(q-1) := by
    rw [gram,(raw t).2.2]; dsimp [m]; split <;> push_cast <;> ring
  have ray : Panels.ray b t 2=if t=1 then -o+v+w else v+w := by
    fin_cases t <;> simp [o,v,w,Panels.ray,Panels.weights,combine,Fin.sum_univ_four]
  obtain ⟨a,ha,eq⟩ := source_scale b t 2
  let p := unitLift (sourcePoint b t 2)
  have pp : lor p p=1 := (lift_pair _ _).trans (pair_self _)
  have norm : lor (Panels.ray b t 2) (Panels.ray b t 2)=a*a := by
    rw [eq,lor_smul_left,map_smul,smul_eq_mul,show lor p p=1 from pp,mul_one]
  have dist : a*pairing (sourcePoint b t 0) (sourcePoint b t 2)=lor o (Panels.ray b t 2) := by
    rw [material_vertex,eq,map_smul,smul_eq_mul]; exact congrArg (a*·) (lift_pair _ _).symm
  have vo := (lor_comm v o).trans ov
  have wo := (lor_comm w o).trans ow
  have wv := (lor_comm w v).trans vw
  rw [ray] at norm dist
  by_cases hex : t=1
  · simp only [hex,if_true,lor_add_left,lor_neg_left,map_add,map_neg,oo,ov,ow,vo,vv,vw,wo,wv,ww,m] at norm dist ⊢
    change _=2*q-1
    have h : a=pairing (sourcePoint b 1 0) (sourcePoint b 1 2) := by
      apply (mul_left_cancel₀ ha.ne'); linarith only [norm,dist]
    rw [h] at dist
    linarith only [dist]
  · simp only [hex,if_false,lor_add_left,map_add,ov,ow,vv,vw,wv,ww,m] at norm dist ⊢
    change _=q
    have h : a=2*pairing (sourcePoint b t 0) (sourcePoint b t 2) := by
      apply (mul_left_cancel₀ ha.ne' : ∀ {x y : ℝ},a*x=a*y → x=y)
      linarith only [norm,dist]
    rw [h] at dist
    linarith only [dist]

theorem face_kind (b : Bool) (x y : Frame) (vertex : pointAt b x 0=pointAt b y 0)
    (center : pointAt b x 2=pointAt b y 2) : (x.1=1 ↔ y.1=1) := by
  have dist (z : Frame) : pairing (pointAt b z 0) (pointAt b z 2)^2=(if z.1=1 then 2*length b-1 else length b) := by
    rw [←corner_distance b z.1]; exact congrArg (·^2) (pairing_motion (representation.motion z.2) _ _)
  have eq := dist x
  rw [vertex,center,dist] at eq
  by_cases hx : x.1=1 <;> by_cases hy : y.1=1 <;> simp only [hx,hy,if_true,if_false] at eq ⊢ <;> first | exact Iff.rfl | exfalso; linarith only [eq,edge_positive b]

/-- With fixed destination type there is at most one outward placement,
even without a covering, disjointness, or a pre-existing register. -/
theorem seam_unique_tag (b : Bool) (r : I4) (x y z : Frame) (sy : GeometricSeam b r x y)
    (sz : GeometricSeam b r x z) (tag : y.1=z.1) : y=z := by
  let p := pointAt b y r
  let q := pointAt b z r
  let L := lor (unitLift p-unitLift q)
  have zero (j : I4) (ne : j≠r) : L ((chamber b x).ray j)=0 := by
    obtain ⟨a,_,eq⟩ := scaled_corner b x j
    have metric (v : Frame) : pairing (pointAt b v r) (pointAt b v j)=pairing (sourcePoint b v.1 r) (sourcePoint b v.1 j) :=
      pairing_motion (representation.motion v.2) _ _
    have same := (metric y).trans ((tag ▸ metric z).symm)
    rw [sy.1 j ne,sz.1 j ne] at same
    simp only [L,p,q,eq,map_smul,smul_eq_mul,lor_sub_left,show ∀ a b,lor (unitLift a) (unitLift b)=pairing a b from lift_pair,same,sub_self,mul_zero]
  let d := L ((chamber b x).ray r)/(chamber b x).scale
  have prop : L=d • (chamber b x).form r := (chamber b x).proportional r L zero
  have null : L (unitLift p+unitLift q)=0 := by simp only [L,map_add,lor_sub_left,show ∀ a b,lor (unitLift a) (unitLift b)=pairing a b from lift_pair,pair_self,pair_sym q p]; ring
  rw [prop,LinearMap.smul_apply,smul_eq_mul,map_add] at null
  have vanish : d=0 := (mul_eq_zero.mp null).resolve_right (add_neg sy.2 sz.2).ne
  have zeroForm : L=0 := by rw [prop,vanish,zero_smul]
  have tip : p=q := by
    apply unitLift_inj
    apply sub_eq_zero.mp
    exact null_tangent p (DFunLike.congr_fun zeroForm _) (DFunLike.congr_fun zeroForm _)
  apply tuple_injective b
  exact Prod.ext tag (funext fun j=>by by_cases eq : j=r; exact eq ▸ tip; exact (sy.1 j eq).trans (sz.1 j eq).symm)

theorem recognize_face_seam (b : Bool) (x y : Frame) (seam : GeometricSeam b 3 x y) :
    let e := findCode b x.1 3 y.1
    (reads b e).src=x.1 ∧ (reads b e).rank=3 ∧ (reads b e).dst=y.1 ∧ y=advance b x e := by
  let e := findCode b x.1 3 y.1
  have kinds := face_kind b x y (seam.1 0 (by decide)).symm (seam.1 2 (by decide)).symm
  have lookup : ∀ c t u,(t=1 ↔ u=1) → let k := reads c (findCode c t 3 u); k.src=t ∧ k.rank=3 ∧ k.dst=u := by decide
  obtain ⟨src,rk,dst⟩ := lookup b x.1 y.1 kinds
  refine ⟨src,rk,dst,?_⟩
  apply seam_unique_tag b 3 x y _ seam _ dst.symm
  have geo := model_seam b x e src
  change (reads b e).rank=3 at rk
  rwa [rk] at geo

end
end SquareHex.MixedMoves.Canonical
#print axioms SquareHex.MixedMoves.Canonical.model_seam
#print axioms SquareHex.MixedMoves.Canonical.face_kind
#print axioms SquareHex.MixedMoves.Canonical.seam_unique_tag
#print axioms SquareHex.MixedMoves.Canonical.recognize_face_seam
