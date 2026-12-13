import NativeBlockShapes
import Mathlib.Analysis.Convex.Extreme

/-! A cospherical native cell is fixed by intrinsic subdivision. In
particular, re-presenting any recovered block by its measured facets
and running the construction again returns exactly that block. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section

private theorem same_pole {p c : Point} (sub : tangentSpace p≤tangentSpace c) : p=c := by
  let P := unitLift p
  let Q := unitLift c
  let b := pairing p c
  let V := Q-b • P
  have pp : lor P P=1 := (lift_pair _ _).trans (pair_self _)
  have qq : lor Q Q=1 := (lift_pair _ _).trans (pair_self _)
  have pq : lor P Q=b := lift_pair _ _
  have t : V∈tangentSpace p := by
    change lor P (Q-b • P)=0; rw [map_sub,map_smul,smul_eq_mul,pp,pq]; ring
  have tc : lor Q V=0 := sub t
  have vp : lor V P=0 := (lor_comm _ _).trans t
  have null : lor V V=0 := by
    change lor V (Q-b • P)=0; rw [map_sub,map_smul,smul_eq_mul,lor_comm V Q,tc,vp]; ring
  have e : Q=b • P := sub_eq_zero.mp (null_tangent p vp null)
  rw [e,lor_smul_left,map_smul,smul_eq_mul,pp] at qq
  have bp : 0<b := div_pos (ChamberNearest.Klein.mixedPositive _ _) (mul_pos (radius_pos _) (radius_pos _))
  have b1 : b=1 := by nlinarith [mul_pos (show 0<b+1 by linarith) (show 0<b+1 by linarith)]
  apply unitLift_inj; simpa [b1,P,Q] using e.symm

variable {I : Type*} [Finite I] (C : CellData I)

omit [Finite I] in
theorem native_vertex_extreme {v : Point} (h : Vertex C v) :
    flat v∈(nativeBody C).extremePoints ℝ := by
  obtain ⟨i,f,P,face,hv⟩ := h
  obtain ⟨mem,n,peak⟩ := P.peaks.mpr hv
  have here : v∈facets C.rows i := face ▸ mem
  refine ⟨here.1,?_⟩
  intro x hx y hy segment
  obtain ⟨t,ht,eq⟩ := openSegment_eq_image_lineMap ℝ x y ▸ segment
  have ev (l : Triple →ᵃ[ℝ] ℝ) : l (flat v)=(1-t)*l x+t*l y := by
    rw [←eq,l.apply_lineMap,AffineMap.lineMap_apply_ring]
  have e := ev (affineRow (C.rows i))
  rw [here.2] at e
  have a : 0<1-t := sub_pos.mpr ht.2
  have b : 0<t := ht.1
  have vanX : affineRow (C.rows i) x=0 := by
    apply (hx i).eq_of_not_lt
    intro neg
    linarith only [e,mul_neg_of_pos_of_neg a neg,mul_nonpos_of_nonneg_of_nonpos b.le (hy i)]
  have vanY : affineRow (C.rows i) y=0 := by
    apply (hy i).eq_of_not_lt
    intro neg
    linarith only [e,mul_nonpos_of_nonneg_of_nonpos a.le (hx i),mul_neg_of_pos_of_neg b neg]
  let X := kleinEquiv.symm ⟨x,C.inBall hx⟩
  let Y := kleinEquiv.symm ⟨y,C.inBall hy⟩
  let l := affineRow (four n.x n.y n.z 0)
  have val (z : Point) : l (flat z)=n.dot z.val := by simp [l,affineRow,four,flat,xyz,V.dot]
  have bound : l y≤l (flat v) := by
    change l (flat Y)≤_
    rw [val,val]
    by_cases same : Y=v
    · rw [same]
    · exact (peak Y (face.symm ▸ ⟨hy,vanY⟩) same).le
  by_contra ne
  have diff : X≠v := fun h => ne (congrArg flat h)
  have less : l x<l (flat v) := by
    change l (flat X)<_; rw [val,val]
    exact peak X (face.symm ▸ ⟨hx,vanX⟩) diff
  linarith only [ev l,mul_pos a (sub_pos.mpr less),mul_nonneg b.le (sub_nonneg.mpr bound)]

/-- No location of the common circumcenter is postulated. The rank of
each actual full block forces its own empty-sphere observer to be that
same physical point. Coverage then gives exactly one block. -/
theorem cospherical_fixed {a c : Point} (base : Vertex C a)
    (sphere : ∀ v, Vertex C v → pairing c v=pairing c a) :
    fullBlocks C a={nativeBody C} := by
  have all (B) (hb : B∈fullBlocks C a) : B=dualBlock (physicalSites C a) c := by
    obtain ⟨full,p,strict,rfl⟩ := hb
    have inside : flat p∈nativeBody C := fun i => (strict i).le
    have incl : rootSpan C p≤tangentSpace c := by
      apply Submodule.span_le.mpr
      rintro d ⟨⟨w,dir⟩,_⟩
      have ed := w.property.choose_spec.choose_spec.1
      obtain ⟨hx,hy⟩ := edge_vertices ed
      have zero : lor (normal C w) (unitLift c)=0 := by
        change value (row w.property.choose w.property.choose_spec.choose) c=0
        rw [wall_value,sphere _ hx,sphere _ hy,sub_self]
      change lor (unitLift c) d=0
      have rev := (lor_comm _ _).trans zero
      rcases dir with rfl|rfl
      · exact rev
      · rw [map_neg,rev,neg_zero]
    rw [full_root_span C base inside full] at incl
    rw [same_pole incl]
  have cover := full_dual_cover C base
  have one : (fullBlocks C a).Nonempty := by
    have pt : C.interiorPoint∈⋃₀ fullBlocks C a := cover.symm ▸ (show C.interiorPoint∈nativeBody C from fun i => (C.strict i).le)
    obtain ⟨B,b,_⟩ := mem_sUnion.mp pt
    exact ⟨B,b⟩
  obtain ⟨B,b⟩ := one
  have only : fullBlocks C a={B} := by
    ext D
    exact ⟨fun h => (all D h).trans (all B b).symm,fun h => (mem_singleton_iff.mp h).symm ▸ b⟩
  exact only.trans (congrArg singleton (by simpa only [only,sUnion_singleton] using cover))

/-- Re-subdivision of every actual recovered block is idempotent for
any finite native-facet presentation of that block. -/
theorem subdivision_idempotent {J : Type*} [Finite J] (D : CellData J)
    {a b : Point} (anchor : Vertex D b)
    (block : nativeBody D∈fullBlocks C a) : fullBlocks D b={nativeBody D} := by
  obtain ⟨_,p,_,eq⟩ := block
  let S := nearestSet (physicalSites C a) p
  have on (v : Point) (hv : Vertex D v) : v∈S := by
    have h := native_vertex_extreme D hv
    rw [eq] at h
    obtain ⟨v',hv',id⟩ := extremePoints_convexHull_subset h
    exact flat_inj id ▸ hv'
  apply cospherical_fixed D anchor (c:=p)
  intro v hv
  exact le_antisymm ((on v hv).2 b (on b anchor).1) ((on b anchor).2 v (on v hv).1)

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.native_vertex_extreme
#print axioms SquareHex.NativeSites.cospherical_fixed
#print axioms SquareHex.NativeSites.subdivision_idempotent
