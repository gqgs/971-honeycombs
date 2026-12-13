import NativeFaceWalls
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.NormedSpace.Connected

/-! Plane sections of actual compact, full-dimensional polyhedra, using
only their ambient halfspaces. The plane may contain several facet contacts. -/
namespace SquareHex.Section
open Set Census.Geometry
noncomputable section

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def poly (a : I → E →ᵃ[ℝ] ℝ) : Set E := {x | ∀ i, a i x ≤ 0}
def boundary (a : I → E →ᵃ[ℝ] ℝ) : Set E := {x | x ∈ poly a ∧ ∃ i, a i x = 0}

private theorem poly_closed (a : I → E →ᵃ[ℝ] ℝ) : IsClosed (poly a) := by
  have eq : poly a = ⋂ i, {x | a i x ≤ 0} := by ext; simp [poly]
  exact eq ▸ isClosed_iInter (fun i => isClosed_le (a i).continuous_of_finiteDimensional continuous_const)

omit [FiniteDimensional ℝ E] in
private theorem poly_convex (a : I → E →ᵃ[ℝ] ℝ) : Convex ℝ (poly a) := by
  intro x hx y hy u v hu hv huv i
  have eq := (a i).apply_lineMap x y v
  rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_ring] at eq
  change a i (u • x+v • y) ≤ 0
  rw [show u=1-v by linarith,eq]
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos hu (hx i),mul_nonpos_of_nonneg_of_nonpos hv (hy i),huv,
    congrArg (· * (a i x)) huv]

private theorem strict_open [Finite I] (a : I → E →ᵃ[ℝ] ℝ) : IsOpen {x | ∀ i, a i x < 0} := by
  have eq : {x | ∀ i, a i x < 0} = ⋂ i, {x | a i x < 0} := by ext; simp
  exact eq ▸ isOpen_iInter_of_finite (fun i => isOpen_lt (a i).continuous_of_finiteDimensional continuous_const)

theorem boundary_eq [Finite I] (a : I → E →ᵃ[ℝ] ℝ) {o : E} (inside : ∀ i, a i o < 0) :
    boundary a = frontier (poly a) := by
  ext x; rw [frontier,(poly_closed a).closure_eq]
  constructor
  · rintro ⟨hx,i,hi⟩
    refine ⟨hx,fun openAt => ?_⟩
    let y := AffineMap.lineMap o x (2:ℝ)
    have far : 0 < a i y := by
      rw [show a i y = _ from (a i).apply_lineMap o x 2,AffineMap.lineMap_apply_ring,hi]
      linarith [inside i]
    have cl : x ∈ closure (openSegment ℝ x y) :=
      segment_subset_closure_openSegment (left_mem_segment ℝ x y)
    obtain ⟨z,hz,hseg⟩ := mem_closure_iff.mp cl _ isOpen_interior openAt
    obtain ⟨t,ht,rfl⟩ := openSegment_eq_image_lineMap ℝ x y ▸ hseg
    have le := interior_subset hz i
    rw [(a i).apply_lineMap,AffineMap.lineMap_apply_ring,hi] at le
    linarith [mul_pos ht.1 far]
  · rintro ⟨hx,out⟩
    refine ⟨hx,?_⟩
    by_contra! allne
    exact out (mem_interior.mpr ⟨_,fun z hz j => (hz j).le,strict_open a,fun i => (hx i).lt_of_ne (allne i)⟩)

/-- A plane-section boundary is preconnected as soon as the intersection
is bounded, has a strict point, and its affine chart has dimension ≥2. -/
theorem boundary_preconnected [Finite I] (a : I → E →ᵃ[ℝ] ℝ) {o : E}
    (inside : ∀ i, a i o < 0) (compact : IsCompact (poly a)) (rank : 1 < Module.rank ℝ E) :
    IsPreconnected (boundary a) := by
  rw [boundary_eq a inside]
  have ne : (interior (poly a)).Nonempty :=
    ⟨o,mem_interior.mpr ⟨_,fun _ h i => (h i).le,strict_open a,inside⟩⟩
  obtain ⟨e,_,_,eq⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (poly_convex a) ne compact.isBounded
  have pre := (isPreconnected_sphere rank (0:E) 1).image e.symm e.symm.continuous.continuousOn
  rw [←eq] at pre
  change IsPreconnected (e.toEquiv.symm '' (e.toEquiv '' frontier (poly a))) at pre
  rwa [Equiv.symm_image_image] at pre

omit [FiniteDimensional ℝ E] in
private theorem strict_cut (a : I → E →ᵃ[ℝ] ℝ) (w : E →ᵃ[ℝ] ℝ) {o u v : E}
    (inside : ∀ i, a i o < 0) (pu : u ∈ poly a) (pv : v ∈ poly a) (lo : w u < 0) (hi : 0 < w v) :
    ∃ x, w x=0 ∧ ∀ i, a i x < 0 := by
  have mix (z : E) (pz : z ∈ poly a) (op : w o * w z < 0) :
      ∃ x, w x=0 ∧ ∀ i, a i x < 0 := by
    let t := w o / (w o - w z)
    have opp := mul_neg_iff.mp op
    have ht : 0<t ∧ t<1 := by
      rcases opp with ⟨h,j⟩ | ⟨h,j⟩
      · have den : 0 < w o-w z := by linarith
        exact ⟨div_pos h den,(div_lt_one den).mpr (by linarith)⟩
      · have den : w o-w z < 0 := by linarith
        exact ⟨div_pos_of_neg_of_neg h den,(div_lt_one_of_neg den).mpr (by linarith)⟩
    refine ⟨AffineMap.lineMap o z t,?_,?_⟩
    · rw [w.apply_lineMap,AffineMap.lineMap_apply_ring]
      have eq : t*(w o-w z)=w o := div_mul_cancel₀ _ (by rintro same; have := sub_eq_zero.mp same; rw [this] at op; nlinarith [sq_nonneg (w z)])
      linarith only [eq]
    · intro i; rw [(a i).apply_lineMap,AffineMap.lineMap_apply_ring]
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) (inside i))
        (mul_nonpos_of_nonneg_of_nonpos ht.1.le (pz i))
  rcases lt_trichotomy (w o) 0 with h|h|h
  · exact mix v pv (mul_neg_of_neg_of_pos h hi)
  · exact ⟨o,h,inside⟩
  · exact mix u pu (mul_neg_of_pos_of_neg h lo)

/-- Within the true three-dimensional coordinate space the portion of
the polyhedron boundary on any cutting affine plane is preconnected.
No tracing, connectivity or cyclic incidence is assumed of the cut. -/
theorem cut_boundary [Finite I] (a : I → Triple →ᵃ[ℝ] ℝ) (w : Triple →ᵃ[ℝ] ℝ)
    (compact : IsCompact (poly a)) {o u v} (inside : ∀ i, a i o < 0)
    (pu : u ∈ poly a) (pv : v ∈ poly a) (lo : w u < 0) (hi : 0 < w v) :
    IsPreconnected (boundary a ∩ {x | w x=0}) := by
  obtain ⟨c,wc,strict⟩ := strict_cut a w inside pu pv lo hi
  let K := (LinearMap.ker w.linear)
  let m : K →ᵃ[ℝ] Triple := (AffineMap.const ℝ K c) + K.subtype.toAffineMap
  have mv (z : K) : m z=c+z.val := rfl
  have mz (z : K) : w (m z)=0 := by
    rw [mv,add_comm]; change w (z.val +ᵥ c)=0
    rw [w.map_vadd]; change w.linear z.val+w c=0
    rw [show w.linear z.val=0 from z.property,wc,add_zero]
  let r := fun i => (a i).comp m
  have central (i) : r i 0 < 0 := by simpa [r,m] using strict i
  have emb : Topology.IsClosedEmbedding m := by
    have closed : IsClosed (K : Set Triple) := isClosed_eq w.linear.continuous_of_finiteDimensional continuous_const
    exact (Homeomorph.addLeft c).isClosedEmbedding.comp closed.isClosedEmbedding_subtypeVal
  have dim := w.linear.finrank_range_add_finrank_ker
  have bound := Submodule.finrank_le (LinearMap.range w.linear)
  have rank : 1 < Module.rank ℝ K := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simp [Module.finrank_prod] at dim bound
    change 1 < Module.finrank ℝ (LinearMap.ker w.linear)
    omega
  have hc := boundary_preconnected r central (emb.isCompact_preimage compact) rank
  have im : m '' boundary r = boundary a ∩ {x | w x=0} := by
    ext x
    constructor
    · rintro ⟨z,⟨hz,i,hi⟩,rfl⟩; exact ⟨⟨hz,i,hi⟩,mz z⟩
    · rintro ⟨⟨hx,i,hi⟩,wx⟩
      have sub : w.linear (x-c) = 0 := by
        rw [show w.linear (x-c) = w x - w c from w.linearMap_vsub _ _,wc,wx,sub_zero]
      let z : K := ⟨x-c,sub⟩
      have p : m z=x := by rw [mv]; change c+(x-c)=x; abel
      refine ⟨z,⟨?_,i,?_⟩,p⟩
      · intro j; change a j (m z) ≤ 0; simpa [p] using hx j
      · change a i (m z)=0; simpa [p] using hi
  exact im ▸ hc.image m (m.continuous_of_finiteDimensional.continuousOn)

end
end SquareHex.Section
#print axioms SquareHex.Section.cut_boundary
