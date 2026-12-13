import MixedKleinSections

/-! A simplex in the future Klein cone, with its four inward equations.
All hypotheses of this representation are proved below for every registered
mixed placement. The held-side geometry is invariant under ambient rebasing. -/
namespace SquareHex.MixedMoves.KleinFans
open Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Variable.Polygon Set Template
noncomputable section

structure Tetra where
  ray : I4→R4
  form : I4→R4→ₗ[ℝ]ℝ
  scale : ℝ
  positive : 0<scale
  dual : ∀ i j,form i (ray j)=if i=j then scale else 0
  physical : ∀ i,∃ (p : Point) (a : ℝ),0<a ∧ ray i=a • unitLift p

namespace Tetra
variable (P : Tetra)

theorem evaluate (r) (c : I4→ℝ) : P.form r (combine c P.ray)=c r*P.scale := by
  simp [combine,P.dual,smul_eq_mul,mul_ite]

theorem spans : Submodule.span ℝ (range P.ray)=⊤ := by
  have li : LinearIndependent ℝ P.ray := by
    apply Fintype.linearIndependent_iff.mpr
    intro c eq j
    change combine c P.ray=0 at eq
    have h := P.evaluate j c
    rw [eq,map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right P.positive.ne'
  exact li.span_eq_top_of_card_eq_finrank' (by simp)

theorem halfspaces (z : R4) : z∈Panels.cone P.ray ↔ ∀ r,0≤P.form r z := by
  constructor
  · rintro ⟨c,h,rfl⟩ r; rw [P.evaluate]; exact mul_nonneg (h r) P.positive.le
  · intro h
    let B := basisOfTopLeSpanOfCardEqFinrank P.ray P.spans.ge (by simp)
    have val : (B : I4→R4)=P.ray := coe_basisOfTopLeSpanOfCardEqFinrank ..
    have eq : combine (B.repr z) P.ray=z := by rw [←val]; exact B.sum_repr z
    refine ⟨_,fun j=>?_,eq⟩
    have v:=h j; rw [←eq,P.evaluate] at v
    exact nonneg_of_mul_nonneg_left v P.positive

theorem time (j : I4) : 0<P.ray j 3 := by
  obtain ⟨p,a,ha,eq⟩ := P.physical j
  rw [eq]; change 0<a*(1/radius p)
  exact mul_pos ha (one_div_pos.mpr (radius_pos p))

def normalize (z : R4) : Triple := (z 0/z 3,z 1/z 3,z 2/z 3)
theorem at_normalize {z : R4} (nz : z 3≠0) : sectionMap (normalize z)=(z 3)⁻¹ • z := by
  funext i; fin_cases i <;> simp [sectionMap,hom,vec,normalize,four,div_eq_mul_inv,mul_comm,nz]

theorem normal_point (j : I4) : ∃ p : Point,flat p=normalize (P.ray j) := by
  obtain ⟨p,a,ha,eq⟩ := P.physical j
  refine ⟨p,?_⟩
  rw [eq]
  simp [normalize,flat,xyz,unitLift,hom,four,Pi.smul_apply,smul_eq_mul]
  constructor <;> first | (constructor <;> field_simp [ha.ne',(radius_pos p).ne']) | field_simp [ha.ne',(radius_pos p).ne']

theorem vertex_mem (j : I4) : normalize (P.ray j)∈cut P.ray := by
  apply (P.halfspaces _).mpr
  rw [at_normalize (P.time j).ne']
  intro r
  rw [map_smul,P.dual]
  split_ifs <;> simp [smul_eq_mul,mul_nonneg (inv_nonneg.mpr (P.time j).le) P.positive.le]

theorem full : (interior (cut P.ray)).Nonempty := by
  let z := combine (fun _=>1) P.ray
  have tm : 0<z 3 := by
    change 0<(∑ i,(1:ℝ) • P.ray i) 3
    simp only [one_smul,Finset.sum_apply,Fin.sum_univ_four]
    linarith only [P.time 0,P.time 1,P.time 2,P.time 3]
  let U := ⋂ r,{x : Triple | 0<P.form r (sectionMap x)}
  have op : IsOpen U := isOpen_iInter_of_finite fun r=>isOpen_lt continuous_const
    (((P.form r).toAffineMap.comp sectionMap).continuous_of_finiteDimensional)
  have mem : normalize z∈U := by
    apply mem_iInter.mpr; intro r
    change 0<P.form r (sectionMap (normalize z))
    rw [at_normalize tm.ne',map_smul,P.evaluate]
    simpa only [one_mul,smul_eq_mul] using mul_pos (inv_pos.mpr tm) P.positive
  refine ⟨_,interior_maximal (t:=U) ?_ op mem⟩
  exact fun p hp=>(P.halfspaces _).mpr (fun r=>(show 0<P.form r (sectionMap p) from mem_iInter.mp hp r).le)

theorem section_convex : Convex ℝ (cut P.ray) := by
  have eq : cut P.ray=⋂ r,((P.form r).toAffineMap.comp sectionMap) ⁻¹' Ici 0 := by
    ext x; exact (P.halfspaces _).trans (by simp)
  rw [eq]
  exact convex_iInter (fun r=>(convex_Ici (0:ℝ)).affine_preimage _)

theorem section_hull : cut P.ray=convexHull ℝ (range (fun j=>normalize (P.ray j))) := by
  apply Subset.antisymm
  · rintro x ⟨c,hc,eq⟩
    let w (i : I4) := c i*P.ray i 3
    have ev (i : I4) : ∑ j,c j*P.ray j i=sectionMap x i := by
      simpa [combine,Finset.sum_apply] using congrFun eq i
    have sum : ∑ i,w i=1 := ev 3
    apply mem_convexHull_of_exists_fintype (s:=range (fun j=>normalize (P.ray j))) w
      (fun j=>normalize (P.ray j)) (fun i=>mul_nonneg (hc i) (P.time i).le) sum (fun j=>mem_range_self j)
    have coord (r : I4) : (∑ j,w j*(P.ray j r/P.ray j 3))=sectionMap x r := by
      rw [←ev]; apply Finset.sum_congr rfl
      intro j _; unfold w; field_simp [(P.time j).ne']
    exact Prod.ext (by simpa [normalize,Fin.sum_univ_four] using coord 0)
      (Prod.ext (by simpa [normalize,Fin.sum_univ_four] using coord 1)
        (by simpa [normalize,Fin.sum_univ_four] using coord 2))
  · exact convexHull_min (fun _ ⟨j,e⟩=>e ▸ P.vertex_mem j) P.section_convex

theorem flat_body : flat '' (flat ⁻¹' cut P.ray)=cut P.ray := by
  refine Subset.antisymm (image_preimage_subset ..) (fun x hx=>?_)
  have incl : cut P.ray⊆ball := by
    rw [P.section_hull]
    apply convexHull_min _ ballConvex
    rintro _ ⟨j,rfl⟩
    obtain ⟨p,eq⟩ := P.normal_point j
    change normalize (P.ray j)∈ball
    rw [←eq]; exact (kleinEquiv p).property
  let p := kleinEquiv.symm ⟨x,incl hx⟩
  have eq : flat p=x := congrArg Subtype.val (kleinEquiv.apply_symm_apply _)
  exact ⟨p,by change flat p∈cut P.ray; rw [eq]; exact hx,eq⟩

theorem compact_body : IsCompact (flat ⁻¹' cut P.ray) := by
  rw [(MetricSpace.isometry_induced flat flat_inj).isEmbedding.isCompact_iff,P.flat_body,P.section_hull]
  exact (finite_range _).isCompact_convexHull

theorem connected_body : IsPreconnected (flat ⁻¹' cut P.ray) := by
  rw [←(MetricSpace.isometry_induced flat flat_inj).isEmbedding.isInducing.isPreconnected_image,P.flat_body]
  exact P.section_convex.isPreconnected

theorem proportional (r : I4) (L : R4→ₗ[ℝ]ℝ) (vanish : ∀ j,j≠r → L (P.ray j)=0) :
    L=(L (P.ray r)/P.scale) • P.form r := by
  apply LinearMap.ext_on_range P.spans
  intro j
  simp only [LinearMap.smul_apply,smul_eq_mul,P.dual]
  by_cases e : j=r
  · simp [e,P.positive.ne']
  · simp [Ne.symm e,vanish j e]

/-- The three common material rays and the strict opposite-side test. -/
structure Across (Q : Tetra) (r : I4) : Prop where
  share : ∀ j,j≠r → Q.ray j=P.ray j
  other : P.form r (Q.ray r)<0

variable {P} {Q : Tetra} {r : I4}
theorem Across.flip (A : P.Across Q r) :
    ∃ c : ℝ,c<0 ∧ Q.form r=c • P.form r := by
  have eq := P.proportional r (Q.form r) (fun j ne=>by rw [←A.share j ne,Q.dual,if_neg (Ne.symm ne)])
  refine ⟨_,?_,eq⟩
  have v := DFunLike.congr_fun eq (Q.ray r)
  simp only [Q.dual,if_true,LinearMap.smul_apply,smul_eq_mul] at v
  by_contra! nn
  exact (not_le_of_gt Q.positive) (v ▸ mul_nonpos_of_nonneg_of_nonpos nn A.other.le)

theorem Across.panel (A : P.Across Q r) {z : R4} (hp : z∈Panels.cone P.ray) (on : P.form r z=0) :
    z∈Panels.cone Q.ray := by
  obtain ⟨c,hc,eq⟩ := hp
  have van := P.evaluate r c
  rw [eq,on] at van
  have zero := (mul_eq_zero.mp van.symm).resolve_right P.positive.ne'
  refine ⟨c,hc,?_⟩
  rw [←eq]; apply Finset.sum_congr rfl
  intro j _; by_cases e : j=r
  · rw [e,zero,zero_smul,zero_smul]
  · rw [A.share j e]

theorem Across.on_plane (A : P.Across Q r) {z : R4} (hp : z∈Panels.cone P.ray) (hq : z∈Panels.cone Q.ray) :
    P.form r z=0 := by
  obtain ⟨a,neg,eq⟩ := A.flip
  have n := (Q.halfspaces _).mp hq r
  rw [eq,LinearMap.smul_apply,smul_eq_mul] at n
  exact le_antisymm (nonpos_of_mul_nonneg_right n neg) ((P.halfspaces _).mp hp r)

theorem Across.rim (A : P.Across Q r) {z : R4} (hp : z∈Panels.cone P.ray) (hq : z∈Panels.cone Q.ray)
    (d : I4) (on : Q.form d z=0) : P.form d z=0 := by
  have plane := A.on_plane hp hq
  obtain ⟨c,hc,eq⟩ := hp
  have qr := P.evaluate r c
  rw [eq,plane] at qr
  have zero := (mul_eq_zero.mp qr.symm).resolve_right P.positive.ne'
  have same : combine c Q.ray=combine c P.ray := by
    apply Finset.sum_congr rfl; intro j _; by_cases e : j=r
    · rw [e,zero,zero_smul,zero_smul]
    · rw [A.share j e]
  have qd := Q.evaluate d c
  rw [same,eq,on] at qd
  rw [←eq,P.evaluate,(mul_eq_zero.mp qd.symm).resolve_right Q.positive.ne',zero_mul]

end Tetra

def physicalTetra (b : Bool) (t : I4) (g : GroupOfMotions) : Tetra where
  ray := rebase g (Panels.ray b t)
  form r := (Panels.wall b t r).comp (linearPlacement g).symm.toLinearMap
  scale := Panels.scale t
  positive := by unfold Panels.scale; split <;> norm_num
  dual i j := by simp [rebase,Panels.wall_ray]
  physical j := by
    obtain ⟨p,a,ha,eq⟩ := actual_rays b t j
    exact ⟨(representation.motion g).toEquiv p,a,ha,by
      rw [rebase,eq,map_smul]; change _ • motionLift _ (unitLift _)=_; rw [motion_lift]⟩

end
end SquareHex.MixedMoves.KleinFans
#print axioms SquareHex.MixedMoves.KleinFans.Tetra.section_hull
#print axioms SquareHex.MixedMoves.KleinFans.Tetra.compact_body
#print axioms SquareHex.MixedMoves.KleinFans.Tetra.Across.rim
