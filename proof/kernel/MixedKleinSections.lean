import MixedProjectedResidues

/-! Projective sections of the *actual* developed Lorentz cones. A
separating covector in four dimensions restricts to a nonzero affine
functional on the time-one section, including after an arbitrary rebase. -/
namespace SquareHex.MixedMoves.KleinFans
open Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Variable.Polygon Set Template
noncomputable section

def sectionMap : Triple →ᵃ[ℝ] R4 where
  toFun x := hom (vec x)
  linear := {
    toFun := fun x=>four x.1 x.2.1 x.2.2 0
    map_add' := by intro x y; funext i; fin_cases i <;> simp [four]
    map_smul' := by intro c x; funext i; fin_cases i <;> simp [four] }
  map_vadd' := by intro x y; funext i; fin_cases i <;> simp [hom,vec,four]

def cut (v : I4→R4) := sectionMap ⁻¹' Panels.cone v
def baseBody (b : Bool) (t : I4) := flat ⁻¹' cut (Panels.ray b t)
def rebase (g : GroupOfMotions) (v : I4→R4) := fun j=>linearPlacement g (v j)

theorem cone_image (g : GroupOfMotions) (v : I4→R4) (x : R4) :
    linearPlacement g x∈Panels.cone (rebase g v) ↔ x∈Panels.cone v := by
  have eq (c) : combine c (rebase g v)=linearPlacement g (combine c v) := by simp [combine,rebase]
  exact ⟨fun ⟨c,h,e⟩=>⟨c,h,(linearPlacement g).injective ((eq c).symm.trans e)⟩,
         fun ⟨c,h,e⟩=>⟨c,h,(eq c).trans (congrArg _ e)⟩⟩

theorem cone_scale (v : I4→R4) {a : ℝ} (pos : 0<a) (z : R4) :
    a • z ∈ Panels.cone v ↔ z∈Panels.cone v := by
  have mul (k : ℝ) (nonneg : 0≤k) (x : R4) (h : x∈Panels.cone v) : k • x∈Panels.cone v := by
    obtain ⟨c,hc,rfl⟩ := h
    exact ⟨fun i=>k*c i,fun i=>mul_nonneg nonneg (hc i),by simp [combine,Finset.smul_sum,smul_smul]⟩
  refine ⟨fun h=>?_,mul a pos.le z⟩
  simpa [smul_smul,pos.ne'] using mul a⁻¹ (inv_nonneg.mpr pos.le) _ h

theorem section_at (p : Point) : sectionMap (flat p)=radius p • unitLift p := by
  funext i
  simp [sectionMap,flat,xyz,vec,unitLift,Pi.smul_apply,smul_eq_mul]
  field_simp [(radius_pos p).ne']

theorem moved_body (g : GroupOfMotions) (v : I4→R4) (p : Point) :
    flat ((representation.motion g).toEquiv p)∈cut (rebase g v) ↔ flat p∈cut v := by
  change sectionMap _∈Panels.cone _ ↔ sectionMap _∈Panels.cone _
  rw [section_at,section_at,cone_scale _ (radius_pos _),cone_scale _ (radius_pos _),←motion_lift]
  exact cone_image g v _

private theorem row_survives {L : R4→ₗ[ℝ]ℝ} (ne : L≠0) :
    ∃ z : Triple, L (sectionMap z)≠0 := by
  by_contra! all
  apply ne
  apply LinearMap.ext
  intro x
  have eq : x=sectionMap (x 0,x 1,x 2)+(x 3-1) • sectionMap 0 := by
    funext i; fin_cases i <;> simp [sectionMap,hom,vec,four]
  rw [eq,map_add,map_smul,all,all,smul_zero,zero_add]; rfl

private theorem weak_side {v : I4→R4} {L : R4→ₗ[ℝ]ℝ} (h : ∀ j,0≤L (v j))
    {z : Triple} (hz : z∈cut v) : 0≤L (sectionMap z) := by
  obtain ⟨c,hc,eq⟩ := hz
  rw [←eq]
  simp only [combine,map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_nonneg (fun i _=>mul_nonneg (hc i) (h i))

theorem disjoint_cuts {I : Type*} {k : ℕ} {T : Atlas I} {B : Bank I k} {b : Bool}
    (H : Checked b T) (cert : Separated b T B) (g : GroupOfMotions) {t u : I} (ne : t≠u) :
    Disjoint (interior (cut (rebase g (developedRay H t)))) (interior (cut (rebase g (developedRay H u)))) := by
  obtain ⟨L,proper,left,right⟩ := separates H cert ne
  let K := L.comp (linearPlacement g).symm.toLinearMap
  have val (z : R4) : K (linearPlacement g z)=L z := by simp [K]
  have nz : K≠0 := by
    intro zero
    apply proper
    apply LinearMap.ext
    intro z
    rw [←val,zero]; rfl
  let f := K.toAffineMap.comp sectionMap
  have h (z) : f z=K (sectionMap z) := rfl
  apply Set.disjoint_left.mpr
  intro x hx hy
  let U := interior (cut (rebase g (developedRay H t))) ∩ interior (cut (rebase g (developedRay H u)))
  obtain ⟨z,hz,off⟩ := SquareHex.Patch.avoid_affine_walls (I:=Unit) (fun _=>f)
    (fun _=>row_survives nz) (U:=U) (isOpen_interior.inter isOpen_interior) ⟨x,hx,hy⟩
  have a := weak_side (L:=K) (v:=rebase g (developedRay H t)) (fun j=>(val _).symm ▸ left j) (interior_subset hz.1)
  have n := weak_side (L:=-K) (v:=rebase g (developedRay H u)) (fun j=>neg_nonneg.mpr ((val _).symm ▸ right j)) (interior_subset hz.2)
  exact off () ((h z).trans (le_antisymm (neg_nonneg.mp n) a))

def normNum (b : Bool) (t j : I4) :=
  let c := Panels.weights t j
  zsum (fun i=>zscale (c i) (zsum (fun k=>zscale (c k) (gnum b t i k))))

private theorem norms : ∀ b t j,positive b (normNum b t j) := by decide
private theorem weights_time : ∀ t j, 0<∑ i,Panels.weights t j i := by decide

theorem actual_rays (b : Bool) (t j : I4) : ∃ (p : Point) (a : ℝ), 0<a ∧
    Panels.ray b t j=a • unitLift p := by
  let y := Panels.ray b t j
  let c := Panels.weights t j
  have expand (z : R4) : lor z y=∑ i,(c i:ℝ)*lor z (frame b t i) := by simp [y,Panels.ray,combine,c]
  have ev (v : I4→Z) : zval b (zsum v)=∑ k,zval b (v k) := by simp [zsum,zval,Fin.sum_univ_four]; ring
  have norm : zval b (normNum b t j)=8*(den b:ℝ)*lor y y := by
    rw [expand]
    have step (i) : lor y (frame b t i)=∑ k,(c k:ℝ)*lor (frame b t i) (frame b t k) := by
      rw [lor_comm,expand]
    simp only [normNum,ev,zval_scale,measured_gram,step,Fin.sum_univ_four,c]; ring
  have n := pos_sound (norms b t j)
  rw [norm] at n
  have dpos : 0<(den b:ℝ) := by cases b <;> norm_num [den]
  have timelike : 0<lor y y := pos_of_mul_pos_right n (by positivity)
  have wt : (0:ℝ)<∑ i,(c i:ℝ) := by exact_mod_cast weights_time t j
  have time : 0<y 3 := by
    have common : 0<commonTime (shape t) (length b) := by
      apply Real.sqrt_pos.mpr
      have hn : 0≤(normCode (shape t):ℝ) := by cases shape t <;> norm_num [normCode]
      positivity
    have eq : y 3=(∑ i,(c i:ℝ))*commonTime (shape t) (length b) := by
      simp [y,c,Panels.ray,combine,frame,site,prototype_lift,prototypeLift,four,Fin.sum_univ_four]; ring
    rw [eq]; exact mul_pos wt common
  let a := Real.sqrt (lor y y)
  have ap : 0<a := Real.sqrt_pos.mpr timelike
  have sq : a^2=lor y y := Real.sq_sqrt timelike.le
  obtain ⟨p,atP⟩ := of_time (a⁻¹ • y) (by
    rw [map_smul,lor_comm,map_smul,smul_eq_mul,smul_eq_mul,←sq]
    field_simp [ap.ne']) (by exact mul_pos (inv_pos.mpr ap) time)
  exact ⟨p,a,ap,by rw [←atP,smul_smul,mul_inv_cancel₀ ap.ne',one_smul]⟩

end
end SquareHex.MixedMoves.KleinFans
#print axioms SquareHex.MixedMoves.KleinFans.moved_body
#print axioms SquareHex.MixedMoves.KleinFans.disjoint_cuts
#print axioms SquareHex.MixedMoves.KleinFans.actual_rays
