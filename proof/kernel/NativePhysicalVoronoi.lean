import NativeInteriorLifts

/-! The intrinsic arrangement is precisely the clipped metric Voronoi
diagram of the physical sites. Every site lies in its native cell. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section

def nativeBody {I : Type*} (C : CellData I) := poly (fun i => affineRow (C.rows i))

theorem nativeConvex {I : Type*} (C : CellData I) : Convex ℝ (nativeBody C) := by
  have eq : nativeBody C = ⋂ i, {z | affineRow (C.rows i) z ≤ 0} := by ext; simp [nativeBody,poly]
  exact eq ▸ convex_iInter (fun i => (convex_Iic (0:ℝ)).affine_preimage (affineRow (C.rows i)))

def score (z : R4) : Triple →ᵃ[ℝ] ℝ := (-2 : ℝ) • affineRow (fun j => (weight j:ℝ)*z j)
theorem score_eq (z : R4) (x : Triple) : score z x=observer x z := by
  simp [score,observer,affineRow,evalRow,linear,hom,vec,four,weight,Fin.sum_univ_four]; ring
theorem score_metric (p q : Point) : score (unitLift q) (flat p) = -2*radius p*pairing p q := by
  change (-2:ℝ) * affineRow (fun j => (weight j:ℝ)*unitLift q j) (flat p)=_
  rw [row_at]
  change -2 * (lor (unitLift q) (unitLift p) * radius p)=_
  rw [lor_comm,show lor (unitLift p) (unitLift q)=pairing p q from lift_pair p q]; ring

theorem strict_metric {p q : Point} (ne : p≠q) : 1<pairing p q := by
  have b := coordinateBound p q
  rw [←pairing_sq] at b
  have pos : 0<pairing p q := div_pos (ChamberNearest.Klein.mixedPositive p q) (mul_pos (radius_pos _) (radius_pos _))
  by_contra! le
  have eq : (p.val.x-q.val.x)^2+(p.val.y-q.val.y)^2+(p.val.z-q.val.z)^2≤0 := by
    nlinarith only [b,mul_nonneg (sub_nonneg.mpr le) (show 0≤1+pairing p q by linarith)]
  apply ne
  apply flat_inj
  apply Prod.ext
  · change p.val.x=q.val.x; nlinarith [sq_nonneg (p.val.y-q.val.y),sq_nonneg (p.val.z-q.val.z),sq_nonneg (p.val.x-q.val.x)]
  · apply Prod.ext
    · change p.val.y=q.val.y; nlinarith [sq_nonneg (p.val.x-q.val.x),sq_nonneg (p.val.z-q.val.z),sq_nonneg (p.val.y-q.val.y)]
    · change p.val.z=q.val.z; nlinarith [sq_nonneg (p.val.x-q.val.x),sq_nonneg (p.val.y-q.val.y),sq_nonneg (p.val.z-q.val.z)]

theorem unitLift_inj : Function.Injective unitLift := by
  intro p q eq
  by_contra ne
  have h := strict_metric ne
  rw [←lift_pair,eq,lift_pair,pair_self] at h
  exact (lt_irrefl _) h

variable {I : Type*} [Finite I] (C : CellData I)
local instance : Fintype (Walls C) := Fintype.ofFinite _

/-- Including boundary junctions, a strict chamber is available whose
weak inequalities contain the given point. -/
theorem chamber_cover {anchor : Point} (base : Vertex C anchor) {x : Triple} (hx : x∈nativeBody C) :
    ∃ s, (chamber C s).Nonempty ∧ x∈closure (chamber C s) := by
  classical
  let f := wallForm C
  let a := flat anchor
  let s (i) := decide (0 < (if f i x=0 then f i a else f i x))
  let g (i) := SquareHex.Zone.oriented (s i) (f i)
  have ha := actual_chamber C base
  have off (i) : f i a≠0 := by
    have h := ha.2 i
    change 0<SquareHex.Zone.oriented (signAt C anchor i) (f i) a at h
    cases e : signAt C anchor i <;> simp [SquareHex.Zone.oriented,e] at h <;> linarith
  have zero (i) (h : f i x=0) : g i x=0 ∧ 0<g i a := by
    rcases lt_or_gt_of_ne (off i) with n|p
    · simp [g,s,h,SquareHex.Zone.oriented,n,n.not_gt]
    · simp [g,s,h,SquareHex.Zone.oriented,p]
  have non (i) (h : f i x≠0) : 0<g i x := by
    rcases lt_or_gt_of_ne h with n|p
    · simp [g,s,h,SquareHex.Zone.oriented,n,n.not_gt]
    · simp [g,s,h,SquareHex.Zone.oriented,p]
  let U := ⋂ i : {w // f w x≠0}, {y | 0<g i.val y}
  have op : IsOpen U := isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (g i.val).continuous_of_finiteDimensional)
  have mem : x∈U := mem_iInter.mpr (fun i => non i.val i.property)
  obtain ⟨z,zu,zs⟩ := mem_closure_iff.mp (segment_subset_closure_openSegment (left_mem_segment ℝ x a)) U op mem
  have inside := (nativeConvex C).segment_subset hx ha.1 (openSegment_subset_segment _ _ _ zs)
  obtain ⟨t,ht,rfl⟩ := openSegment_eq_image_lineMap ℝ x a ▸ zs
  have ok : (chamber C s).Nonempty := by
    refine ⟨_,inside,?_⟩
    intro i
    by_cases h : f i x=0
    · change 0<g i (AffineMap.lineMap x a t)
      rw [(g i).apply_lineMap,AffineMap.lineMap_apply_ring,(zero i h).1,mul_zero,zero_add]
      exact mul_pos ht.1 (zero i h).2
    · exact mem_iInter.mp zu (⟨i,h⟩ : {w // f w x≠0})
  refine ⟨s,ok,?_⟩
  change x∈closure (SquareHex.Zone.positive (nativeBody C) g)
  rw [SquareHex.Zone.chamber_closure (P:=nativeBody C) C.compact.isClosed (nativeConvex C) g ok]
  exact ⟨hx,fun i => by by_cases h : f i x=0; exact (zero i h).1.ge; exact (non i h).le⟩

private def topScore (anchor : Point) (x : Triple) :=
  SquareHex.Zone.height 1 (liftOrigin C anchor) (halfNormal C) (observer x)

private theorem attains {s : Walls C → Bool} (ok : (chamber C s).Nonempty) (a : Point) {x : Triple} (hx : x∈nativeBody C) :
    score (chamberSite C a s) x=topScore C a x ↔ x∈closure (chamber C s) := by
  rw [score_eq]
  change (observer x) (SquareHex.Zone.site _ 1 _ s)=_ ↔ x∈closure (SquareHex.Zone.positive (nativeBody C) _)
  unfold topScore
  rw [SquareHex.Zone.site_eq_iff _ one_pos,SquareHex.Zone.chamber_closure (P:=nativeBody C) C.compact.isClosed (nativeConvex C) _ ok]
  constructor
  · intro h
    refine ⟨hx,fun i => ?_⟩
    have e := h i
    cases k : s i <;> simpa [SquareHex.Zone.oriented,k,observation C x] using e
  · intro h i
    have v := h.2 i
    cases k : s i <;> simpa [SquareHex.Zone.oriented,k,observation C x] using v

theorem strict_best (anchor : Point) {s t : Walls C → Bool} {x : Triple} (hx : x∈chamber C s) (ne : t≠s) :
    score (chamberSite C anchor t) x < score (chamberSite C anchor s) x := by
  have strict (i) : 0<(if s i then observer x (halfNormal C i) else -observer x (halfNormal C i)) := by
    have h := hx.2 i
    cases k : s i <;> simpa [SquareHex.Zone.oriented,k,observation C x] using h
  rw [score_eq,score_eq]
  change observer x (SquareHex.Zone.site _ 1 _ t) < observer x (SquareHex.Zone.site _ 1 _ s)
  rw [(SquareHex.Zone.site_eq_iff _ one_pos _ _ s).2 (fun i => (strict i).le)]
  apply (SquareHex.Zone.site_le _ one_pos _ _ t).lt_of_ne
  intro eq
  have weak := (SquareHex.Zone.site_eq_iff _ one_pos _ _ t).1 eq
  apply ne; funext i
  have h := weak i
  have g := strict i
  cases a : s i <;> cases b : t i <;> simp [a,b] at h g ⊢ <;> linarith

/-- This is the clipped Voronoi region in affine Lorentz score
coordinates. For future-unit sites the score is minus the distance
cosine times the same strictly positive observer factor. -/
theorem closed_voronoi {anchor : Point} (base : Vertex C anchor) {s} (ok : (chamber C s).Nonempty)
    {x : Triple} (hx : x∈nativeBody C) : x∈closure (chamber C s) ↔
      ∀ t, (chamber C t).Nonempty → score (chamberSite C anchor t) x≤score (chamberSite C anchor s) x := by
  constructor
  · intro h t _
    rw [((attains C ok anchor hx).2 h),score_eq]
    exact SquareHex.Zone.site_le _ one_pos _ _ _
  · intro h
    obtain ⟨t,ht,tc⟩ := chamber_cover C base hx
    apply (attains C ok anchor hx).1
    exact le_antisymm (by rw [score_eq]; exact SquareHex.Zone.site_le _ one_pos _ _ _)
      (((attains C ht anchor hx).2 tc) ▸ h t ht)

private def winners (anchor : Point) (s : Walls C → Bool) : Set Triple :=
  ⋂ t : {t // (chamber C t).Nonempty ∧ t≠s},
    {x | score (chamberSite C anchor t.val) x < score (chamberSite C anchor s) x}

private theorem winner_open (a : Point) (s : Walls C → Bool) : IsOpen (winners C a s) :=
  isOpen_iInter_of_finite (fun t => isOpen_lt (score (chamberSite C a t.val)).continuous_of_finiteDimensional (score (chamberSite C a s)).continuous_of_finiteDimensional)
private theorem winner_convex (a : Point) (s : Walls C → Bool) : Convex ℝ (winners C a s) :=
  convex_iInter fun t => by
    have eq : {x | score (chamberSite C a t.val) x<score (chamberSite C a s) x} =
        (score (chamberSite C a s)-score (chamberSite C a t.val)) ⁻¹' Set.Ioi 0 := by
      ext x; change _ ↔ 0<score (chamberSite C a s) x-score (chamberSite C a t.val) x; rw [sub_pos]; rfl
    exact eq ▸ (convex_Ioi (0:ℝ)).affine_preimage _

/-- The physical site belongs to its own strict sign chamber. This
includes containment in the compact native cell and excludes a site
lying on any of the recovered walls. -/
theorem native_site_in_chamber {anchor : Point} (base : Vertex C anchor) {s} (ok : (chamber C s).Nonempty)
    {q : Point} (lift : chamberSite C anchor s=unitLift q) : flat q∈chamber C s := by
  classical
  let K := nativeBody C
  let U := winners C anchor s
  obtain ⟨x,hx⟩ := ok
  have wx : x∈U := mem_iInter.mpr (fun t => strict_best C anchor hx t.property.2)
  have wq : flat q∈U := by
    apply mem_iInter.mpr
    intro t
    obtain ⟨r,hr⟩ := native_future_unit C base t.property.1
    have ne : q≠r := by
      intro e
      have lt := strict_best C anchor hx t.property.2
      rw [lift,hr,e] at lt
      exact (lt_irrefl _) lt
    change score (chamberSite C anchor t.val) (flat q)<score (chamberSite C anchor s) (flat q)
    rw [hr,lift,score_metric,score_metric,pair_self]
    nlinarith only [mul_pos (radius_pos q) (sub_pos.mpr (strict_metric ne))]
  have insideU {y} (uy : y∈U) (ky : y∈K) : y∈closure (chamber C s) := by
    apply (closed_voronoi C base ⟨x,hx⟩ ky).2
    intro t ht
    by_cases e : t=s
    · rw [e]
    · exact (mem_iInter.mp uy (⟨t,ht,e⟩ : {t // (chamber C t).Nonempty ∧ t≠s})).le
  by_cases boundary : ∃ z : Point, ∃ i : I, z∈facets C.rows i ∧ flat z∈closure (chamber C s)
  · obtain ⟨z,i,hz,touch⟩ := boundary
    obtain ⟨v,hv,eq,site⟩ := closure_boundary_site C base ⟨x,hx⟩ hz touch
    have same := unitLift_inj (site.symm.trans lift)
    exact same ▸ eq ▸ actual_chamber C hv
  · have interiorK {y} (uy : y∈U) (ky : y∈K) : y∈interior K := by
      have strict (i) : affineRow (C.rows i) y<0 := (ky i).lt_of_ne (fun eq => boundary
        ⟨kleinEquiv.symm ⟨y,C.inBall ky⟩,i,⟨ky,eq⟩,insideU uy ky⟩)
      let V := ⋂ i, {y | affineRow (C.rows i) y<0}
      exact mem_interior.mpr ⟨V,fun b h i => (mem_iInter.mp h i).le,isOpen_iInter_of_finite
        (fun i => isOpen_lt (affineRow (C.rows i)).continuous_of_finiteDimensional continuous_const),mem_iInter.mpr strict⟩
    have sub : U⊆interior K :=
      (winner_convex C anchor s).isPreconnected.subset_left_of_subset_union isOpen_interior
        C.compact.isClosed.isOpen_compl (Set.disjoint_left.mpr (fun _ h a => a (interior_subset h)))
        (fun y hy => by by_cases h : y∈K; exact Or.inl (interiorK hy h); exact Or.inr h)
        ⟨x,wx,interiorK wx hx.1⟩
    refine ⟨interior_subset (sub wq),?_⟩
    intro i
    let g := SquareHex.Zone.oriented (s i) (wallForm C i)
    have weak {y} (uy : y∈U) : 0≤g y := by
      have close := insideU uy (interior_subset (sub uy))
      change y ∈ closure (SquareHex.Zone.positive K _) at close
      rw [SquareHex.Zone.chamber_closure (P:=K) C.compact.isClosed (nativeConvex C) _ ⟨x,hx⟩] at close
      exact close.2 i
    apply (weak wq).lt_of_ne'
    intro zero
    let far := AffineMap.lineMap x (flat q) (2:ℝ)
    have neg : g far<0 := by
      rw [show g far=_ from g.apply_lineMap _ _ _,AffineMap.lineMap_apply_ring,zero]
      linarith only [show 0<g x from hx.2 i]
    obtain ⟨z,zu,zs⟩ := mem_closure_iff.mp (segment_subset_closure_openSegment (left_mem_segment ℝ (flat q) far))
      U (winner_open C anchor s) wq
    obtain ⟨t,ht,rfl⟩ := openSegment_eq_image_lineMap ℝ (flat q) far ▸ zs
    have bad := weak zu
    rw [g.apply_lineMap,AffineMap.lineMap_apply_ring,zero,mul_zero,zero_add] at bad
    exact (mul_neg_of_pos_of_neg ht.1 neg).not_ge bad

theorem native_physical_site {anchor : Point} (base : Vertex C anchor) {s} (ok : (chamber C s).Nonempty) :
    ∃! q : Point, chamberSite C anchor s=unitLift q ∧ flat q∈chamber C s := by
  obtain ⟨q,h⟩ := native_future_unit C base ok
  exact ⟨q,⟨h,native_site_in_chamber C base ok h⟩,fun r hr => unitLift_inj (hr.1.symm.trans h)⟩

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.chamber_cover
#print axioms SquareHex.NativeSites.strict_best
#print axioms SquareHex.NativeSites.closed_voronoi
#print axioms SquareHex.NativeSites.native_site_in_chamber
#print axioms SquareHex.NativeSites.native_physical_site
