import NativePhysicalVoronoi

/-! Metric Delaunay blocks in physical Klein coordinates. The
intersection theorem also covers lower-dimensional cells and empty
intersections, without a simplicity assumption. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section

def nearestSet (A : Set Point) (p : Point) := {q | q∈A ∧ ∀ r∈A, pairing p q≤pairing p r}
def dualBlock (A : Set Point) (p : Point) := convexHull ℝ (flat '' nearestSet A p)

private theorem pairPos (p q : Point) : 0<pairing p q :=
  div_pos (ChamberNearest.Klein.mixedPositive p q) (mul_pos (radius_pos p) (radius_pos q))

/-- For two empty-sphere supports, the two physical hulls meet in the
hull of their common nearest sites. One explicit Klein plane exposes
that intersection on both hulls, with opposite weak signs. -/
theorem dual_common_face {A : Set Point} {p z a b : Point} (pa : a∈nearestSet A p) (zb : b∈nearestSet A z) :
    ∃ l : Triple →ᵃ[ℝ] ℝ,
      (∀ y∈dualBlock A p, 0≤l y) ∧ (∀ y∈dualBlock A z, l y≤0) ∧
      dualBlock A p ∩ dualBlock A z = convexHull ℝ (flat '' (nearestSet A p ∩ nearestSet A z)) ∧
      dualBlock A p ∩ {y | l y=0} = dualBlock A p ∩ dualBlock A z ∧
      dualBlock A z ∩ {y | l y=0} = dualBlock A p ∩ dualBlock A z := by
  let u := pairing p a
  let v := pairing z b
  let l := u⁻¹ • score (unitLift p) - v⁻¹ • score (unitLift z)
  have ep (q : Point) (h : q∈A) : q∈nearestSet A p ↔ pairing p q=u := by
    exact ⟨fun g => le_antisymm (g.2 a pa.1) (pa.2 q h),fun e => ⟨h,fun r hr => e ▸ pa.2 r hr⟩⟩
  have ez (q : Point) (h : q∈A) : q∈nearestSet A z ↔ pairing z q=v := by
    exact ⟨fun g => le_antisymm (g.2 b zb.1) (zb.2 q h),fun e => ⟨h,fun r hr => e ▸ zb.2 r hr⟩⟩
  have t (q : Point) : l (flat q) = 2*radius q*(pairing z q/v-pairing p q/u) := by
    change u⁻¹*score (unitLift p) (flat q)-v⁻¹*score (unitLift z) (flat q)=_
    rw [score_metric,score_metric,pair_sym q p,pair_sym q z]; ring
  have up : 0<u := pairPos _ _
  have vp : 0<v := pairPos _ _
  have left (q) (pq : q∈nearestSet A p) : 0≤l (flat q) ∧ (l (flat q)=0 ↔ q∈nearestSet A z) := by
    rw [t,(ep _ pq.1).mp pq,div_self up.ne',ez _ pq.1]
    have lo : 1≤pairing z q/v := (one_le_div vp).mpr (zb.2 _ pq.1)
    have pos : 0<2*radius q := mul_pos (by norm_num) (radius_pos q)
    exact ⟨mul_nonneg pos.le (sub_nonneg.mpr lo),by rw [mul_eq_zero,or_iff_right pos.ne',sub_eq_zero,div_eq_one_iff_eq vp.ne']⟩
  have right (q) (zq : q∈nearestSet A z) : l (flat q)≤0 ∧ (l (flat q)=0 ↔ q∈nearestSet A p) := by
    rw [t,(ez _ zq.1).mp zq,div_self vp.ne',ep _ zq.1]
    have lo : 1≤pairing p q/u := (one_le_div up).mpr (pa.2 _ zq.1)
    have pos : 0<2*radius q := mul_pos (by norm_num) (radius_pos q)
    exact ⟨mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr lo),by
      rw [mul_eq_zero,or_iff_right pos.ne',sub_eq_zero,eq_comm (a:=(1:ℝ)),div_eq_one_iff_eq up.ne']⟩
  let B := convexHull ℝ (flat '' (nearestSet A p ∩ nearestSet A z))
  have lplus (y : Triple) (hy : y∈flat '' nearestSet A p) : 0≤l y := by
    obtain ⟨q,h,rfl⟩ := hy; exact (left q h).1
  have lminus (y : Triple) (hy : y∈flat '' nearestSet A z) : l y≤0 := by
    obtain ⟨q,h,rfl⟩ := hy; exact (right q h).1
  have pbound : dualBlock A p ⊆ {y | 0≤l y} := convexHull_min
    lplus ((convex_Ici (0:ℝ)).affine_preimage l)
  have zbound : dualBlock A z ⊆ {y | l y≤0} := convexHull_min
    lminus ((convex_Iic (0:ℝ)).affine_preimage l)
  have pf : dualBlock A p ∩ {y | l y=0}=B := by
    rw [dualBlock,SquareHex.Patch.zero_face _ l lplus]
    congr 1
    ext y; constructor
    · rintro ⟨⟨q,h,rfl⟩,zero⟩; exact ⟨q,⟨h,(left q h).2.mp zero⟩,rfl⟩
    · rintro ⟨q,⟨h,k⟩,rfl⟩; exact ⟨⟨q,h,rfl⟩,(left q h).2.mpr k⟩
  have zf : dualBlock A z ∩ {y | l y=0}=B := by
    have eq : {y | l y=0}={y | (-l) y=0} := by ext; simp
    rw [eq,dualBlock,SquareHex.Patch.zero_face _ (-l) (show ∀ y ∈ flat '' nearestSet A z, 0≤(-l) y from fun y hy => by simpa using lminus y hy)]
    congr 1
    ext y; constructor
    · rintro ⟨⟨q,h,rfl⟩,zero⟩
      exact ⟨q,⟨(right q h).2.mp (by simpa using zero),h⟩,rfl⟩
    · rintro ⟨q,⟨k,h⟩,rfl⟩; exact ⟨⟨q,h,rfl⟩,by simpa using (right q h).2.mpr k⟩
  have meet : dualBlock A p ∩ dualBlock A z=B := by
    apply Set.Subset.antisymm
    · intro y ⟨x,z⟩
      exact pf ▸ (show y∈dualBlock A p ∩ {y | l y=0} from ⟨x,le_antisymm (zbound z) (pbound x)⟩)
    · exact Set.subset_inter (pf ▸ inter_subset_left) (zf ▸ inter_subset_left)
  exact ⟨l,fun y hy => pbound hy,fun y hy => zbound hy,meet,pf.trans meet.symm,zf.trans meet.symm⟩

variable {I : Type*} [Finite I] (C : CellData I)
def physicalSites (a : Point) : Set Point :=
  {q | ∃ s, (chamber C s).Nonempty ∧ chamberSite C a s=unitLift q}

/-- The closed chamber incidences are exactly the ordinary empty-sphere
ties of the recovered physical sites. -/
theorem metric_incident {a : Point} (base : Vertex C a) {p q : Point} (hp : flat p∈nativeBody C)
    {s} (ok : (chamber C s).Nonempty) (lift : chamberSite C a s=unitLift q) :
    flat p∈closure (chamber C s) ↔ q∈nearestSet (physicalSites C a) p := by
  rw [closed_voronoi C base ok hp]
  constructor
  · intro h
    refine ⟨⟨s,ok,lift⟩,?_⟩
    rintro r ⟨t,ht,rt⟩
    have e := h t ht
    rw [lift,rt,score_metric,score_metric] at e
    by_contra! bad
    nlinarith only [e,mul_pos (radius_pos p) (sub_pos.mpr bad)]
  · intro near t ht
    obtain ⟨r,rt⟩ := native_future_unit C base ht
    have le := near.2 r ⟨t,ht,rt⟩
    rw [rt,lift,score_metric,score_metric]
    nlinarith only [mul_nonneg (radius_pos p).le (sub_nonneg.mpr le)]

theorem native_dual_inside {a : Point} (base : Vertex C a) (p : Point) : dualBlock (physicalSites C a) p ⊆ nativeBody C :=
  convexHull_min (by
    rintro _ ⟨q,h,rfl⟩
    obtain ⟨s,ok,lift⟩ := h.1
    exact (native_site_in_chamber C base ok lift).1) (nativeConvex C)

/-- Every recovered physical block, including at a multiple junction,
meets every other such block in exactly a common exposed hull. -/
theorem native_dual_meet {a : Point} (base : Vertex C a) {p q : Point} (hp : flat p∈nativeBody C)
    (hq : flat q∈nativeBody C) :
    dualBlock (physicalSites C a) p ∩ dualBlock (physicalSites C a) q =
      convexHull ℝ (flat '' (nearestSet (physicalSites C a) p ∩ nearestSet (physicalSites C a) q)) := by
  obtain ⟨s,hs,sp⟩ := chamber_cover C base hp
  obtain ⟨v,vp⟩ := native_future_unit C base hs
  obtain ⟨t,ht,tq⟩ := chamber_cover C base hq
  obtain ⟨w,wq⟩ := native_future_unit C base ht
  obtain ⟨_,_,_,meet,_,_⟩ := dual_common_face ((metric_incident C base hp hs vp).mp sp) ((metric_incident C base hq ht wq).mp tq)
  exact meet

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.dual_common_face
#print axioms SquareHex.NativeSites.metric_incident
#print axioms SquareHex.NativeSites.native_dual_inside
#print axioms SquareHex.NativeSites.native_dual_meet
