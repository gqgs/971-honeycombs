import MixedRankedCarriers

/-! The extreme points of each material carrier recover its original sites.
Their positive unit-lift sum determines its center after any placement. -/
namespace SquareHex.MixedMoves.Canonical.Carriers
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation
open SquareHex.NativeSites SquareHex.RootCodes FreeInventory.Variable.Polygon
open Material KleinFans Template Internal
noncomputable section

theorem code_injective (k : Shape) (q : ℝ) (hq : 1<q) : Function.Injective (prototypePoint k q) := by
  have test : ∀ k : Shape,∀ u∈modelVertices k,∀ v∈modelVertices k,u≠v → 0<distCode k u v := by
    intro k; cases k <;> decide
  intro u v eq; by_contra ne
  have ic : (0:ℝ)<(distCode k u.val v.val:ℝ) := by
    exact_mod_cast test k _ u.property _ v.property (fun e=>ne (Subtype.ext e))
  have val := prototype_metric hq k u v
  rw [eq,pair_self] at val
  change 1=1+(q-1)/8*(distCode k u.val v.val:ℝ) at val
  linarith only [val,mul_pos (div_pos (sub_pos.mpr hq) (by norm_num : (0:ℝ)<8)) ic]

theorem vertex_inj (b : Bool) (x : Frame) (r : I4) : Function.Injective (vertex b x r) := by
  intro u v eq
  exact Subtype.ext (congrArg (fun z : ModelIndex (shape x.1)=>z.val) (code_injective _ _ (edge_positive b) (x.2.val.injective eq)))

theorem number (b : Bool) (x : Frame) (r : I4) : (vertices b x r).card=(codes x.1 r).card := by
  classical
  unfold vertices; rw [Finset.card_image_of_injective _ (vertex_inj ..),Finset.card_univ,Fintype.card_coe]

theorem extreme_set (b : Bool) (x : Frame) (r : I4) :
    (face b x r).extremePoints ℝ=flat '' (vertices b x r : Set Point) := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨i,eq⟩ := members b x r ▸ hp
  let k : ModelIndex (shape x.1) := ⟨i.val,((material_support x.1).2.2.2 r).1 i.property⟩
  have ex := extreme_site (edge_positive b) (shape x.1) k
  change flat (prototypePoint _ _ k)∈(convexHull ℝ (flat '' modelPoints b x.1)).extremePoints ℝ at ex
  rw [←flat_hull] at ex
  have all := move_extreme_vertex (representation.motion x.2) ex
  change flat (vertex b x r i)∈(flat '' solidAt b x).extremePoints ℝ at all
  exact inter_extremePoints_subset_extremePoints_of_subset (facet b x r).subset
    ⟨subset_convexHull ℝ _ (mem_image_of_mem flat hp),eq ▸ all⟩

theorem sites_of_face_eq {b : Bool} {x y : Frame} {i j : I4} (e : face b x i=face b y j) :
    vertices b x i=vertices b y j := by
  apply Finset.coe_injective
  exact flat_inj.image_injective ((extreme_set b x i).symm.trans (e ▸ extreme_set b y j))

theorem center_equation (b : Bool) (x : Frame) (r : I4) : ∃ a : ℝ,0<a ∧
    (∑ p∈vertices b x r,unitLift p)=a • unitLift (pointAt b x r) := by
  classical
  obtain ⟨a,ha,h⟩ := material_center x.2 b x.1 r
  refine ⟨a,ha,?_⟩
  unfold vertices; rw [Finset.sum_image (fun i _ j _ eq=>vertex_inj _ _ _ eq)]
  change (∑ i : Idx x.1 r,unitLift (vertex b x r i))=_
  change _=a • unitLift ((representation.motion x.2).toEquiv (sourcePoint b x.1 r))
  rw [←h,←Finset.sum_attach (s:=codes x.1 r)]
  apply Finset.sum_congr rfl; intro i _
  change unitLift ((representation.motion x.2).toEquiv _)=_
  rw [←motion_lift,←Material.lifted]

theorem center_class {b : Bool} {x y : Frame} {i j : I4} (eq : face b x i=face b y j) :
    i=j ∧ pointAt b x i=pointAt b y j := by
  have s := sites_of_face_eq eq
  have counts := (number b x i).symm.trans ((congrArg Finset.card s).trans (number b y j))
  have table : ∀ t u i j : I4,(codes t i).card=(codes u j).card → i=j := by decide
  obtain ⟨a,ap,ax⟩ := center_equation b x i
  obtain ⟨c,cp,cy⟩ := center_equation b y j
  have id : a • unitLift (pointAt b x i)=c • unitLift (pointAt b y j) := by rw [←ax,←cy,s]
  exact ⟨table _ _ _ _ counts,flat_inj ((normalized_lift _ ap).symm.trans
    ((congrArg Tetra.normalize id).trans (normalized_lift _ cp)))⟩

private theorem center_weights (b : Bool) (x : Frame) (r : I4) :
    ∃ w : Point→ℝ,(∀ i∈vertices b x r,0<w i) ∧
      (vertices b x r).centerMass w flat=flat (pointAt b x r) := by
  classical
  let S := vertices b x r
  let o := pointAt b x r
  obtain ⟨c,pos,eq⟩ := center_equation b x r
  let scale := radius o / c
  have k : 0<scale := div_pos (radius_pos o) pos
  let w (i : Point) := scale/radius i
  have aff : ∑ i∈S,w i • sectionMap (flat i)=sectionMap (flat o) := by
    calc
      _ = scale • ∑ i∈S,unitLift i := by
        rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro i _
        rw [section_at,smul_smul,show w i*radius i=scale by unfold w; field_simp [(radius_pos _).ne']]
      _ = _ := by rw [eq,smul_smul,section_at,show scale*c=radius o by unfold scale; field_simp [pos.ne']]
  have coord (j : I4) := congrFun aff j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at coord
  have one : ∑ i∈S,w i=1 := by simpa [sectionMap,hom,vec,four] using coord 3
  refine ⟨w,fun i _=>div_pos k (radius_pos _),?_⟩
  change S.centerMass w flat=flat o
  rw [Finset.centerMass_eq_of_sum_1 _ _ one]
  exact Prod.ext (by simpa [sectionMap,hom,vec,four,Prod.fst_sum,Prod.snd_sum] using coord 0)
    (Prod.ext (by simpa [sectionMap,hom,vec,four,Prod.fst_sum,Prod.snd_sum] using coord 1)
      (by simpa [sectionMap,hom,vec,four,Prod.fst_sum,Prod.snd_sum] using coord 2))

def chain (b : Bool) (x : Frame) : Chains.Chain 4 where
  carrier := face b x
  corner i := flat (pointAt b x i)
  nested := fun _ _ h=>convexHull_mono (Set.image_mono (vertices_mono b x h))
  convex _ := convex_convexHull _ _
  inside r := by
    obtain ⟨w,pos,eq⟩ := center_weights b x r
    have ne : (vertices b x r).Nonempty := Finset.card_pos.mp (number b x r ▸ ((material_support x.1).2.2.2 r).2.1)
    exact eq ▸ (convex_convexHull ℝ _).centerMass_mem (fun j hj=>(pos j hj).le) (Finset.sum_pos pos ne)
      (fun j hj=>subset_convexHull ℝ _ (mem_image_of_mem flat hj))
  center r F cv f mem := by
    classical
    obtain ⟨w,pos,eq⟩ := center_weights b x r
    have inc : ∀ j∈vertices b x r,flat j∈face b x r := fun j hj=>subset_convexHull ℝ _ (mem_image_of_mem flat hj)
    have all : ∀ j∈vertices b x r,flat j∈F :=
      fun j hj=>Chains.positive_member _ w flat f (convex_convexHull ℝ _) pos inc (eq.symm ▸ mem) hj
    exact convexHull_min (by rintro _ ⟨j,hj,rfl⟩; exact all j hj) cv

end
end SquareHex.MixedMoves.Canonical.Carriers
#print axioms SquareHex.MixedMoves.Canonical.Carriers.extreme_set
#print axioms SquareHex.MixedMoves.Canonical.Carriers.center_class
#print axioms SquareHex.MixedMoves.Canonical.Carriers.chain
