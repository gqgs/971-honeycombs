import MixedInternalFrames

/-! The unordered body of a centered metric atom determines all its
material sites. Motions are projective in Klein coordinates; the proof
transports finite geodesic hulls and uses a strict supporting functional. -/
namespace SquareHex.MixedMoves.Internal
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation
open SquareHex.NativeSites SquareHex.NativeWall SquareHex.RootCodes FreeInventory.Variable.Polygon KleinFans
noncomputable section

private theorem exposed_hull {W : Set Triple} {v : Triple} (h : v∈W) (l : Triple→ᵃ[ℝ]ℝ)
    (peak : ∀ z∈W,z=v ∨ l v<l z) : v∈(convexHull ℝ W).extremePoints ℝ := by
  let C : Set Triple := {x | x=v ∨ l v<l x}
  have cv : Convex ℝ C := by
    apply convex_iff_openSegment_subset.mpr
    intro x hx y hy z member
    obtain ⟨t,ht,eq⟩ := openSegment_eq_image_lineMap ℝ x y ▸ member
    have left : 0<1-t := sub_pos.mpr ht.2
    change x=v ∨ l v<l x at hx
    change y=v ∨ l v<l y at hy
    change z=v ∨ l v<l z
    rw [←eq]
    rcases hx with rfl|hx
    · rcases hy with rfl|hy
      · left; simp
      · right; rw [l.apply_lineMap,AffineMap.lineMap_apply_ring]
        linarith only [mul_pos ht.1 (sub_pos.mpr hy)]
    · right; rw [l.apply_lineMap,AffineMap.lineMap_apply_ring]
      have bound : l v≤l y := hy.elim (fun e=>e ▸ le_rfl) le_of_lt
      linarith only [mul_pos left (sub_pos.mpr hx),mul_nonneg ht.1.le (sub_nonneg.mpr bound)]
  have incl : convexHull ℝ W⊆C := convexHull_min (fun z hz=>peak z hz) cv
  refine ⟨subset_convexHull ℝ W h,?_⟩
  intro x hx y hy mid
  rcases incl hx with eq|gt
  · exact eq
  · have bound : l v≤l y := (incl hy).elim (fun e=>e ▸ le_rfl) le_of_lt
    obtain ⟨t,ht,eq⟩ := openSegment_eq_image_lineMap ℝ x y ▸ mid
    have val : l v=(1-t)*l x+t*l y := by rw [←eq,l.apply_lineMap,AffineMap.lineMap_apply_ring]
    linarith only [val,mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr gt),mul_nonneg ht.1.le (sub_nonneg.mpr bound)]

private theorem distinct_codes : ∀ k : Shape,∀ i∈modelVertices k,∀ j∈modelVertices k,
    i≠j → 0<distCode k i j := by intro k; cases k <;> decide

theorem extreme_site {q : ℝ} (hq : 1<q) (k : Shape) (i : ModelIndex k) :
    flat (prototypePoint k q i)∈(prototypeBody k q).extremePoints ℝ := by
  let p := prototypePoint k q i
  let l := (lor (unitLift p)).toAffineMap.comp sectionMap
  have ev (j : ModelIndex k) : l (flat (prototypePoint k q j))=
      (commonTime k q)⁻¹*(1+(q-1)/8*(distCode k i.val j.val:ℝ)) := by
    have time : 1/radius (prototypePoint k q j)=commonTime k q :=
      congrFun (prototype_lift k q j) 3
    have rad : radius (prototypePoint k q j)=(commonTime k q)⁻¹ := by rw [←time]; simp
    change lor (unitLift p) (sectionMap (flat _))=_
    rw [section_at,map_smul,smul_eq_mul,rad]
    congr 1
    exact (lift_pair p _).trans (prototype_metric hq k i j)
  have pos : 0<(commonTime k q)⁻¹ := by
    have time : 1/radius p=commonTime k q := congrFun (prototype_lift k q i) 3
    rw [←time]; simpa using radius_pos p
  apply exposed_hull (mem_image_of_mem _ (mem_range_self i)) l
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  by_cases e : i=j
  · exact Or.inl (e ▸ rfl)
  · right; rw [ev,ev]
    have hdist : (0:ℝ)<distCode k i.val j.val := by
      exact_mod_cast distinct_codes k _ i.property _ j.property (fun id=>e (Subtype.ext id))
    have zero : distCode k i.val i.val=0 := by simp [distCode,RootCodes.ip,RootCodes.dot,RootCodes.mat]
    rw [zero,Int.cast_zero,mul_zero,add_zero]
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (mul_pos (div_pos (sub_pos.mpr hq) (by norm_num)) hdist)) pos

def pointHull (S : Set Point) : Set Point := flat ⁻¹' convexHull ℝ (flat '' S)
def modelPoints (b : Bool) (t : I4) := range (prototypePoint (shape t) (length b))

theorem flat_hull (S : Set Point) : flat '' pointHull S=convexHull ℝ (flat '' S) := by
  apply Subset.antisymm (image_preimage_subset ..)
  intro z hz
  have inBall : convexHull ℝ (flat '' S)⊆ball :=
    convexHull_min (by rintro _ ⟨p,_,rfl⟩; exact (kleinEquiv p).property) ballConvex
  let p := kleinEquiv.symm ⟨z,inBall hz⟩
  have eq : flat p=z := congrArg Subtype.val (kleinEquiv.apply_symm_apply _)
  exact ⟨p,by change flat p∈convexHull ℝ (flat '' S); rw [eq]; exact hz,eq⟩

theorem send_hull (g : Motion) {S : Set Point} (fin : S.Finite) :
    g.toEquiv '' pointHull S=pointHull (g.toEquiv '' S) := by
  ext y; obtain ⟨x,rfl⟩ := g.toEquiv.surjective y
  rw [g.toEquiv.injective.mem_set_image]
  exact finite_hull_motion g fin x

variable {S : Type*} {b : Bool} {V : Table S} {s : S} {ok : Valid b V}

def modeledSites (x : Marked.FlagLabel V s ok) :=
  (representation.motion x.val.2).toEquiv '' modelPoints b (V.tag x.val.1)
def modeledBody (x : Marked.FlagLabel V s ok) := pointHull (modeledSites x)

theorem model_points_finite (b : Bool) (t : I4) : (modelPoints b t).Finite := finite_range _

private theorem pull_extreme {b : Bool} (t : I4) (T : Set Point) (h : pointHull (modelPoints b t)=pointHull T)
    (p : Point) (hp : p∈modelPoints b t) : p∈T := by
  obtain ⟨i,rfl⟩ := hp
  have e := extreme_site (edge_positive b) (shape t) i
  have eq : prototypeBody (shape t) (length b)=convexHull ℝ (flat '' T) := by
    change convexHull ℝ (flat '' modelPoints b t)=_
    rw [←flat_hull,h,flat_hull]
  rw [eq] at e
  obtain ⟨z,hz,id⟩ := extremePoints_convexHull_subset e
  exact flat_inj id ▸ hz

/-- A motion carrying the body to a finite vertex hull sends every measured
site to its target generating set. This recovers sites without a proposed
vertex permutation. -/
theorem body_to_sites {S : Type*} {b : Bool} {V : Table S} {s : S} {ok : Valid b V}
    (g : Motion) (x : Marked.FlagLabel V s ok) {T : Set Point} (finiteT : T.Finite)
    (body : g.toEquiv '' modeledBody x=pointHull T) :
    ∀ p∈modeledSites x,g.toEquiv p∈T := by
  let k := representation.motion x.val.2
  let U := k.inv.toEquiv '' (g.inv.toEquiv '' T)
  have eq : pointHull (modelPoints b (V.tag x.val.1))=pointHull U := by
    have e := congrArg (fun A : Set Point=>k.inv.toEquiv '' (g.inv.toEquiv '' A)) body
    change k.toEquiv.symm '' (g.toEquiv.symm '' (g.toEquiv '' pointHull (k.toEquiv '' modelPoints b (V.tag x.val.1))))=_ at e
    rw [Equiv.symm_image_image,←send_hull k (model_points_finite ..),Equiv.symm_image_image] at e
    rw [e]
    change k.inv.toEquiv '' (g.inv.toEquiv '' pointHull T)=pointHull U
    rw [send_hull g.inv finiteT,send_hull k.inv (finiteT.image _)]
  rintro _ ⟨p,hp,rfl⟩
  have h := pull_extreme (V.tag x.val.1) U eq p hp
  change p∈k.toEquiv.symm '' (g.toEquiv.symm '' T) at h
  obtain ⟨z,⟨w,hw,ew⟩,ez⟩ := h
  change g.toEquiv (k.toEquiv p)∈T
  rw [←ez,Equiv.apply_symm_apply,←ew,Equiv.apply_symm_apply]
  exact hw

end
end SquareHex.MixedMoves.Internal
#print axioms SquareHex.MixedMoves.Internal.extreme_site
#print axioms SquareHex.MixedMoves.Internal.body_to_sites
