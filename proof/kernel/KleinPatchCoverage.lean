import ZoneSiteSupport
import Mathlib.Analysis.Convex.PathConnected

/-! A finite union of Klein polyhedra fills its convex hull if every facet
is supported on the entire union or paired across its complete polygon.
The proof constructs a segment avoiding simultaneous crossings. -/
namespace SquareHex.Patch
open Set
open SquareHex.Zone (oriented)
variable {E I A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- An affine function nonzero somewhere is nonzero on a dense open set. -/
private theorem dense_ne_zero (f : E →ᵃ[ℝ] ℝ) (hne : ∃ z, f z ≠ 0) : Dense {x | f x ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U op ⟨a,ha⟩
  by_cases h : f a = 0
  · obtain ⟨z,hz⟩ := hne
    have cl : a ∈ closure (openSegment ℝ a z) :=
      segment_subset_closure_openSegment (left_mem_segment ℝ a z)
    obtain ⟨w,hw,hs⟩ := mem_closure_iff.mp cl U op ha
    rw [openSegment_eq_image_lineMap] at hs
    obtain ⟨t,ht,rfl⟩ := hs
    refine ⟨_,hw,?_⟩
    change f (AffineMap.lineMap a z t) ≠ 0
    simpa [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,h] using (mul_ne_zero ht.1.ne' hz)
  · exact ⟨a,ha,h⟩

/-- Choose a point in a specified open set off finitely many affine hyperplanes. -/
theorem avoid_affine_walls [Finite I] (f : I → E →ᵃ[ℝ] ℝ) (hne : ∀ i, ∃ z, f i z ≠ 0)
    {U : Set E} (op : IsOpen U) (ne : U.Nonempty) : ∃ x ∈ U, ∀ i, f i x ≠ 0 := by
  classical
  letI := Fintype.ofFinite I
  have aux (s : Finset I) (V : Set E) (ov : IsOpen V) (nv : V.Nonempty) :
      ∃ x ∈ V, ∀ i ∈ s, f i x ≠ 0 := by
    induction s using Finset.induction_on generalizing V with
    | empty => simpa using nv
    | insert i s _ ih =>
      let T := {x | f i x ≠ 0}
      have ot : IsOpen T := isOpen_ne_fun (f i).continuous_of_finiteDimensional continuous_const
      obtain ⟨x,⟨hx,hi⟩,hs⟩ := ih (V ∩ T) (ov.inter ot)
        ((dense_ne_zero (f i) (hne i)).inter_open_nonempty V ov nv)
      exact ⟨x,hx,fun j hj => (Finset.mem_insert.mp hj).elim (fun e => e ▸ hi) (hs j)⟩
  simpa using aux Finset.univ U op ne

/-- From a target off every wall, a generic straight segment started
in any prescribed open set encounters at most one wall at any point. -/
theorem generic_segment [Finite I] (w : I → E →ᵃ[ℝ] ℝ)
    (distinct : ∀ i j, i ≠ j → ∃ z, w i z = 0 ∧ w j z ≠ 0)
    {y : E} (off : ∀ i, w i y ≠ 0) {U : Set E} (op : IsOpen U) (ne : U.Nonempty) :
    ∃ x ∈ U, ∀ p ∈ segment ℝ x y, ∀ i j, w i p = 0 → w j p = 0 → i = j := by
  classical
  let det (q : I × I) : E →ᵃ[ℝ] ℝ := if q.1 = q.2 then AffineMap.const ℝ E 1
    else w q.2 y • w q.1 - w q.1 y • w q.2
  have proper (q : I × I) : ∃ z, det q z ≠ 0 := by
    by_cases h : q.1 = q.2
    · exact ⟨0, by simp [det,h]⟩
    · obtain ⟨z,hz,hj⟩ := distinct q.1 q.2 h
      exact ⟨z,by simp [det,h,hz,smul_eq_mul,off q.1,hj]⟩
  obtain ⟨x,hx,hdet⟩ := avoid_affine_walls det proper op ne
  refine ⟨x,hx,?_⟩
  intro p hp i j hi hj
  by_contra h
  have hd := hdet (i,j)
  simp [det,h,smul_eq_mul] at hd
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t,ht,rfl⟩ := hp
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] at hi hj
  have eq : (1-t) * (w j y * w i x - w i y * w j x) = 0 := by
    calc _ = ((1-t)*w i x + t*w i y)*w j y - ((1-t)*w j x + t*w j y)*w i y := by ring
         _ = 0 := by rw [hi,hj]; ring
  rcases mul_eq_zero.mp eq with ht | e
  · have : t = 1 := by linarith
    exact off i (by simpa [this] using hi)
  · exact hd e

/-- Each atom uses a subset of distinct geometric wall planes and a closed
side of each of its selected planes. Coplanar facets of different atoms
use the same plane index, even when they have opposite orientations. -/
structure Data (A I E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  wall : I → E →ᵃ[ℝ] ℝ
  uses : A → I → Prop
  side : A → I → Bool

variable (D : Data A I E)
def sideValue (a : A) (i : I) := oriented (D.side a i) (D.wall i)
def atom (a : A) : Set E := {x | ∀ i, D.uses a i → 0 ≤ sideValue D a i x}
def body : Set E := ⋃ a, atom D a

theorem closed_atom (a : A) : IsClosed (atom D a) := by
  have eq : atom D a = ⋂ i : {i // D.uses a i}, {x | 0 ≤ sideValue D a i x} := by
    ext; simp [atom]
  rw [eq]
  exact isClosed_iInter fun i => isClosed_le continuous_const (sideValue D a i).continuous_of_finiteDimensional

theorem closed_body [Finite A] : IsClosed (body D) :=
  isClosed_iUnion_of_finite (closed_atom D)

/-- At an inward pairing it suffices to check the one whole polygon
of the first atom in the second, with opposite sides of its plane. -/
def paired (a : A) (i : I) : Prop :=
  ∃ b, D.uses b i ∧ D.side b i ≠ D.side a i ∧
    ∀ x ∈ atom D a, D.wall i x = 0 → x ∈ atom D b

def supporting (a : A) (i : I) : Prop :=
  ∀ x ∈ body D, 0 ≤ sideValue D a i x

private def strictOn (a : A) (use : I → Prop) : Set E :=
  ⋂ i : {i // use i}, {x | 0 < sideValue D a i x}

omit [FiniteDimensional ℝ E] in
private theorem mem_strictOn {a : A} {use : I → Prop} {x : E} :
    x ∈ strictOn D a use ↔ ∀ i, use i → 0 < sideValue D a i x := by simp [strictOn]

private theorem open_strictOn [Finite I] (a : A) (use : I → Prop) :
    IsOpen (strictOn D a use) := isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (sideValue D a i).continuous_of_finiteDimensional

omit [FiniteDimensional ℝ E] in
private theorem side_zero {a : A} {i : I} {x : E} :
    sideValue D a i x = 0 ↔ D.wall i x = 0 := by
  cases h : D.side a i <;> simp [sideValue,oriented,h]

/-- Local no-gap test at a generic point of an internal facet. The
neighbors impose opposite signs there. All other active inequalities
remain strict on one open neighborhood, which lies in their union. -/
private theorem union_neighborhood [Finite I] {x : E} {a : A} (ha : x ∈ atom D a)
    (simple : ∀ i j, D.wall i x = 0 → D.wall j x = 0 → i = j)
    (partner : ∀ i, D.uses a i → D.wall i x = 0 → paired D a i) :
    x ∈ interior (body D) := by
  classical
  by_cases h : ∃ i, D.uses a i ∧ D.wall i x = 0
  · obtain ⟨i,ui,hi⟩ := h
    obtain ⟨b,ub,opp,matchFace⟩ := partner i ui hi
    have hb := matchFace x ha hi
    let good (c : A) := fun j => D.uses c j ∧ j ≠ i
    have inside (c : A) (hc : x ∈ atom D c) : x ∈ strictOn D c (good c) := by
      apply (mem_strictOn D).mpr
      rintro j ⟨uj,ne⟩
      exact lt_of_le_of_ne (hc j uj) (fun e => ne (simple j i ((side_zero D).mp e.symm) hi))
    have openB := (open_strictOn D a (good a)).inter (open_strictOn D b (good b))
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (openB.mem_nhds ⟨inside a ha,inside b hb⟩)
    rintro y ⟨ya,yb⟩
    have belong (c : A) (hc : y ∈ strictOn D c (good c)) (si : 0 ≤ sideValue D c i y) :
        y ∈ body D := by
      apply mem_iUnion.mpr
      refine ⟨c, fun j uj => ?_⟩
      by_cases e : j = i
      · simpa [e] using si
      · exact ((mem_strictOn D).mp hc j ⟨uj,e⟩).le
    by_cases s : 0 ≤ sideValue D a i y
    · exact belong a ya s
    · apply belong b yb
      cases e : D.side a i <;> cases e' : D.side b i <;>
        simp_all [sideValue,oriented] <;> linarith
  · let T := strictOn D a (D.uses a)
    have hx : x ∈ T := (mem_strictOn D).mpr fun i ui => lt_of_le_of_ne (ha i ui)
      (fun e => h ⟨i,ui,(side_zero D).mp e.symm⟩)
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset ((open_strictOn D a _).mem_nhds hx)
    exact fun y hy => mem_iUnion.mpr ⟨a,fun i ui => ((mem_strictOn D).mp hy i ui).le⟩

omit [FiniteDimensional ℝ E] in
/-- Halfspace upper bound extended from every atom to their common hull. -/
private theorem supported_hull {a : A} {i : I} (h : supporting D a i) :
    convexHull ℝ (body D) ⊆ {z | 0 ≤ sideValue D a i z} :=
  convexHull_min h ((convex_Ici 0).affine_preimage (sideValue D a i))

/-- A convex target is covered if it meets an atom interior and lies on
the inward side of every unpaired facet. Internal facets are tested on
their complete polygons. No local or global coverage is an input. -/
theorem covers_region [Finite A] [Finite I] (K : Set E) (cv : Convex ℝ K)
    (seed : (interior (body D) ∩ interior K).Nonempty)
    (proper : ∀ i, ∃ z, D.wall i z ≠ 0)
    (distinct : ∀ i j, i ≠ j → ∃ z, D.wall i z = 0 ∧ D.wall j z ≠ 0)
    (facets : ∀ a i, D.uses a i →
      (∀ z ∈ K, 0 ≤ sideValue D a i z) ∨ paired D a i) :
    K ⊆ body D := by
  classical
  have hc := closed_body D
  have core : interior K ⊆ body D := by
    intro y0 hy0
    by_contra outside
    have oo : IsOpen (interior K ∩ (body D)ᶜ) := isOpen_interior.inter hc.isOpen_compl
    obtain ⟨y,⟨ky,uy⟩,off⟩ := avoid_affine_walls D.wall proper oo ⟨y0,hy0,outside⟩
    obtain ⟨x,⟨ix,kx⟩,generic⟩ := generic_segment D.wall distinct off (isOpen_interior.inter isOpen_interior) seed
    let S := segment ℝ x y
    have sub : S ⊆ interior (body D) ∪ (body D)ᶜ := by
      intro p hp
      by_cases hu : p ∈ body D
      · left
        by_cases base : p = x
        · simpa [base] using ix
        obtain ⟨a,ha⟩ := mem_iUnion.mp hu
        apply union_neighborhood D ha (generic p hp)
        intro i ui zero
        rcases facets a i ui with supp | pair
        · exfalso
          change p ∈ segment ℝ x y at hp
          rw [segment_eq_image_lineMap] at hp
          obtain ⟨t,ht,rfl⟩ := hp
          have sx := supp x (interior_subset kx)
          have sy : 0 < sideValue D a i y := lt_of_le_of_ne
            (supp y (interior_subset ky)) (fun e => off i ((side_zero D).mp e.symm))
          have eq := (side_zero D (a := a)).mpr zero
          rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring] at eq
          have : t = 0 := by
            by_contra nz
            have hp := mul_pos (lt_of_le_of_ne ht.1 (Ne.symm nz)) sy
            linarith [mul_nonneg (sub_nonneg.mpr ht.2) sx]
          subst t
          exact base (AffineMap.lineMap_apply_zero x y)
        · exact pair
      · exact Or.inr hu
    have contained := (convex_segment x y).isPreconnected.subset_left_of_subset_union
      isOpen_interior hc.isOpen_compl (Set.disjoint_left.mpr fun _ hv hg => hg (interior_subset hv))
      sub ⟨x,left_mem_segment ℝ x y,ix⟩
    exact uy (interior_subset (contained (right_mem_segment ℝ x y)))
  have close := cv.closure_interior_eq_closure_of_nonempty_interior (seed.mono inter_subset_right)
  intro x hx
  exact closure_minimal core hc (close.symm ▸ subset_closure hx)

/-- The union equals its native convex hull. In particular this rules
out internal cavities and missing codimension-two or -three strata. -/
theorem fills_hull [Finite A] [Finite I] (interiorPoint : (interior (body D)).Nonempty)
    (proper : ∀ i, ∃ z, D.wall i z ≠ 0)
    (distinct : ∀ i j, i ≠ j → ∃ z, D.wall i z = 0 ∧ D.wall j z ≠ 0)
    (facets : ∀ a i, D.uses a i → supporting D a i ∨ paired D a i) :
    body D = convexHull ℝ (body D) := by
  have sub := subset_convexHull ℝ (body D)
  apply sub.antisymm
  apply covers_region D _ (convex_convexHull ℝ _) _ proper distinct
  · exact fun a i ui => (facets a i ui).imp (supported_hull D) id
  · obtain ⟨x,hx⟩ := interiorPoint
    exact ⟨x,hx,interior_mono sub hx⟩

omit [FiniteDimensional ℝ E] in
/-- The zero face of a nonnegative affine inequality on a vertex hull is
the hull of precisely the zero vertices, in any affine dimension. -/
theorem zero_face (v : Set E) (f : E →ᵃ[ℝ] ℝ) (nonneg : ∀ x ∈ v, 0 ≤ f x) :
    convexHull ℝ v ∩ {x | f x = 0} = convexHull ℝ (v ∩ {x | f x = 0}) := by
  have decomp (x : E) : f x = f.linear x + f 0 := congrFun f.decomp x
  let L := -f.linear
  have eq : {x | f x = 0} = {x | L x = f 0} := by
    ext x
    change f x = 0 ↔ -(f.linear x) = f 0
    rw [decomp]; constructor <;> intro h <;> linarith
  rw [eq]
  apply SquareHex.Zone.slice_hull
  intro x hx
  change -(f.linear x) ≤ f 0
  linarith [decomp x, nonneg x hx]

omit [FiniteDimensional ℝ E] in
theorem convex_atom (a : A) : Convex ℝ (atom D a) := by
  intro x hx y hy u v hu hv huv i ui
  exact ((convex_Ici 0).affine_preimage (sideValue D a i)) (hx i ui) (hy i ui) hu hv huv

/-- The type of each test matches the physical gallery check: either
every developed vertex is on the inward side, or the whole zero-vertex
set of this facet occurs in one opposite-side neighbor. -/
def vertexTest (verts : A → Set E) (a : A) (i : I) : Prop :=
  (∀ b x, x ∈ verts b → 0 ≤ sideValue D a i x) ∨
    ∃ b, D.uses b i ∧ D.side b i ≠ D.side a i ∧
      ∀ x ∈ verts a, D.wall i x = 0 → x ∈ verts b

omit [FiniteDimensional ℝ E] in
theorem from_vertices (verts : A → Set E) (rep : ∀ a, atom D a = convexHull ℝ (verts a))
    {a : A} {i : I} (ui : D.uses a i) (test : vertexTest D verts a i) :
    supporting D a i ∨ paired D a i := by
  have vertex_mem (b : A) : verts b ⊆ atom D b := rep b ▸ subset_convexHull ℝ _
  rcases test with exterior | ⟨b,ub,opp,same⟩
  · left
    intro x hx
    obtain ⟨c,hc⟩ := mem_iUnion.mp hx
    rw [rep] at hc
    exact convexHull_min (exterior c) ((convex_Ici 0).affine_preimage (sideValue D a i)) hc
  · right
    refine ⟨b,ub,opp,?_⟩
    intro x hx plane
    have onFace : x ∈ convexHull ℝ (verts a) ∩ {z | sideValue D a i z = 0} :=
      ⟨rep a ▸ hx, (side_zero D).mpr plane⟩
    rw [zero_face _ _ (fun z hz => (vertex_mem a hz) i ui)] at onFace
    exact convexHull_min (fun z hz => vertex_mem b (same z hz.1 ((side_zero D).mp hz.2)))
      (convex_atom D b) onFace

/-- Certified local H/V descriptions plus vertex tests prove geometric
coverage by the actual finitely many convex atoms. The conclusion is a
set equality in the real affine chart, including the boundary. -/
theorem finite_vertex_coverage [Finite A] [Finite I]
    (verts : A → Finset E) (rep : ∀ a, atom D a = convexHull ℝ (verts a : Set E))
    (full : ∃ a x, ∀ i, D.uses a i → 0 < sideValue D a i x)
    (proper : ∀ i, ∃ z, D.wall i z ≠ 0)
    (distinct : ∀ i j, i ≠ j → ∃ z, D.wall i z = 0 ∧ D.wall j z ≠ 0)
    (tests : ∀ a i, D.uses a i → vertexTest D (fun c => ↑(verts c)) a i) :
    body D = convexHull ℝ (⋃ a, (verts a : Set E)) := by
  have vertSub : (⋃ a, (verts a : Set E)) ⊆ body D := by
    rintro x hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨a,rep a ▸ subset_convexHull ℝ _ ha⟩
  have unionSub : body D ⊆ convexHull ℝ (⋃ a, (verts a : Set E)) := by
    intro x hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp hx
    exact convexHull_mono (subset_iUnion (fun c => (verts c : Set E)) a) (rep a ▸ ha)
  refine unionSub.antisymm ?_
  rw [fills_hull D _ proper distinct (fun a i ui => from_vertices D _ rep ui (tests a i ui))]
  · exact convexHull_mono vertSub
  · obtain ⟨a,x,hx⟩ := full
    have h := (mem_strictOn D).mpr hx
    have inc : strictOn D a (D.uses a) ⊆ body D := fun z hz =>
      mem_iUnion.mpr ⟨a, fun i ui => ((mem_strictOn D).mp hz i ui).le⟩
    exact ⟨x, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((open_strictOn D a _).mem_nhds h) inc)⟩

end SquareHex.Patch
#print axioms SquareHex.Patch.generic_segment
#print axioms SquareHex.Patch.covers_region
#print axioms SquareHex.Patch.fills_hull
#print axioms SquareHex.Patch.finite_vertex_coverage
