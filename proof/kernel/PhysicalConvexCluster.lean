import CanonicalMixedUnregisteredGallery

/-! A finite vertex-sign certificate for convex unions of physical flag tetrahedra. -/
namespace SquareHex.MixedMoves.Canonical.ConvexRegions
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal Marked FreeInventory.Variable.Polygon
noncomputable section
variable {I : Type*} {b : Bool} {P : I → MeasuredCell}
abbrev bank (S : Set (Frames b P)) := ⋃ y∈S,regionOf b y.val
def cornersOf (S : Set (Frames b P)) : Set Triple :=
  {p | ∃ y∈S,∃ j,p=Tetra.normalize ((chamber b y.val).ray j)}

/-- Only the panels with missing neighbors have to be tested. -/
def supported (h : FaceIncidence b P) (S : Set (Frames b P)) : Prop :=
  ∀ x∈S,∀ r,neighbor h x r ∉ S → ∀ y∈S,∀ j,
    0 ≤ valueAt (chamber b x.val) r (Tetra.normalize ((chamber b y.val).ray j))

theorem strict_inside_support {A : Set Triple} {o w : Triple} (v : Triple →ᵃ[ℝ] ℝ)
    (inside : o∈interior A) (half : ∀ p∈A,0≤v p) (out : v w<0) : 0<v o := by
  apply lt_of_le_of_ne (half _ (interior_subset inside))
  intro zero
  have cl : o∈closure (openSegment ℝ o w) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ o w)
  obtain ⟨z,hz,seg⟩ := mem_closure_iff.mp cl _ isOpen_interior inside
  obtain ⟨t,ht,rfl⟩ := openSegment_eq_image_lineMap ℝ o w ▸ seg
  have nz := half _ (interior_subset hz)
  rw [v.apply_lineMap,AffineMap.lineMap_apply_ring,←zero,mul_zero,zero_add] at nz
  exact (mul_neg_of_pos_of_neg ht.1 out).not_ge nz

private theorem fill (h : FaceIncidence b P) (loc : CompactIncidence b P)
    (S : Set (Frames b P)) (small : S.Finite) (existsFlag : S.Nonempty)
    (K : Set Triple) (convex : Convex ℝ K) (sub : bank S ⊆ K)
    (cuts : ∀ x∈S,∀ r,neighbor h x r∉S → ∀ p∈K,0≤valueAt (chamber b x.val) r p) :
    bank S=K := by
  let B := bank S
  have closed : IsClosed B := small.isClosed_biUnion (fun y _ => by
    change IsClosed (cut (chamber b y.val).ray)
    rw [(chamber b y.val).section_hull]
    exact (finite_range _).isCompact_convexHull.isClosed)
  have inner : interior K ∩ B ⊆ interior B := by
    rintro p ⟨ip,mem⟩
    obtain ⟨a,ha,inside⟩ := mem_iUnion₂.mp mem
    apply closed_star_neighborhood h loc (S:=S) a ha inside
    intro x hx hit r other
    by_contra off
    let T := chamber b x.val
    let U := chamber b (neighbor h x r).val
    let l := valueAt T r
    have half : K ⊆ l ⁻¹' Ici 0 := fun p hp => cuts x hx r off p hp
    have seam : T.Across U r := actual_across h x r
    have out : l (Tetra.normalize (U.ray r)) < 0 := by
      change T.form r (sectionMap _) < 0
      rw [Tetra.at_normalize (U.time r).ne',map_smul,smul_eq_mul]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (U.time r)) seam.other
    have pos := strict_inside_support l ip (fun z hz => half hz) out
    exact pos.ne' (seam.on_plane hit other)
  obtain ⟨a,ha⟩ := existsFlag
  obtain ⟨o,om⟩ := (chamber b a.val).full
  have contained : regionOf b a.val⊆B := fun p hp=>mem_iUnion₂.mpr ⟨a,ha,hp⟩
  have full : o∈interior K := interior_mono sub (interior_mono contained om)
  have inside : interior K⊆interior B := convex.interior.isPreconnected.subset_left_of_subset_union
    isOpen_interior closed.isOpen_compl (Set.disjoint_left.mpr (fun _ v w=>w (interior_subset v)))
    (by intro p hp; by_cases m : p∈B; exact Or.inl (inner ⟨hp,m⟩); exact Or.inr m)
    ⟨o,full,interior_mono contained om⟩
  have dense := convex.closure_interior_eq_closure_of_nonempty_interior ⟨o,full⟩
  exact sub.antisymm (fun _ hk=>closure_minimal (inside.trans interior_subset) closed (dense.symm ▸ subset_closure hk))


theorem union_hull (h : FaceIncidence b P) (loc : CompactIncidence b P)
    (S : Set (Frames b P)) (small : S.Finite) (existsFlag : S.Nonempty) (sides : supported h S) :
    bank S = convexHull ℝ (cornersOf S) := by
  let B := bank S
  let K := convexHull ℝ (cornersOf S)
  have subset (y : Frames b P) (hy : y∈S) : regionOf b y.val ⊆ K := by
    change cut (chamber b y.val).ray ⊆ K
    rw [(chamber b y.val).section_hull]
    apply convexHull_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨y,hy,j,rfl⟩
  have sub : B⊆K := by
    intro p m
    obtain ⟨y,hy,hp⟩ := mem_iUnion₂.mp m
    exact subset y hy hp

  apply fill h loc S small existsFlag K (convex_convexHull ℝ _) sub
  intro x hx r off
  let l := valueAt (chamber b x.val) r
  change K⊆l ⁻¹' Ici 0
  apply convexHull_min _ ((convex_Ici (0:ℝ)).affine_preimage l)
  rintro _ ⟨y,hy,j,rfl⟩
  exact sides x hx r off y hy j

def envelope (h : FaceIncidence b P) (S : Set (Frames b P)) : Set Triple :=
  {p | ∀ x∈S,∀ r,neighbor h x r∉S → 0≤valueAt (chamber b x.val) r p}

theorem union_halfspaces (h : FaceIncidence b P) (loc : CompactIncidence b P)
    (S : Set (Frames b P)) (small : S.Finite) (existsFlag : S.Nonempty) (sides : supported h S) :
    bank S=envelope h S := by
  have convex : Convex ℝ (envelope h S) := by
    apply convex_iff_openSegment_subset.mpr
    intro p hp q hq u hu x hx r off
    let l := valueAt (chamber b x.val) r
    exact ((convex_Ici (0:ℝ)).affine_preimage l).segment_subset (hp x hx r off) (hq x hx r off)
      (openSegment_subset_segment ℝ p q hu)
  have sub : bank S ⊆ envelope h S := by
    rw [union_hull h loc S small existsFlag sides]
    apply convexHull_min _ convex
    rintro _ ⟨y,hy,j,rfl⟩ x hx r off
    exact sides x hx r off y hy j
  exact fill h loc S small existsFlag _ convex sub (fun x hx r off p hp=>hp x hx r off)

end
end SquareHex.MixedMoves.Canonical.ConvexRegions
#print axioms SquareHex.MixedMoves.Canonical.ConvexRegions.union_hull

#print axioms SquareHex.MixedMoves.Canonical.ConvexRegions.union_halfspaces
