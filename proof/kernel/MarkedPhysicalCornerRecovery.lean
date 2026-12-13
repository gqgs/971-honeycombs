import MarkedMaterialPhysicalTiling

namespace SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites SquareHex.KleinNearest
open KleinFans Template Internal Canonical
noncomputable section
variable {S : Type*} [Fintype S] {T : Table S} {s : S} {ok : Valid true T} {m : S→Bool}

theorem all_sites_extreme (pk : ∀ a r,Nonempty (Packet true T a r))
    (tiling : PhysicalTiling (length true) (region (s:=s) (ok:=ok) m))
    (seed : ∃ (u : FlagLabel T s ok) (q : Point),q∈corners (groupedBody m u))
    (a : S) (routes : ∀ t,∃ w,PathVertices.walkAway T t w=a)
    (x y : FlagLabel T s ok) {v : Point} (inside : v∈groupedBody m x) (site : v∈modeledSites y) :
    v∈corners (groupedBody m x) := by
  have atom : flat v∈(AtomicPhysical.cells y).extremePoints ℝ := by
    rw [AtomicPhysical.whole_model pk]
    change v∈corners (modeledBody y)
    rw [(AtomicPhysical.atom_recovered y).1];exact site
  obtain ⟨target,ht⟩:=PathVertices.extreme_corner pk (fun _=>false) y atom
  obtain ⟨u,q,ep⟩:=seed
  obtain ⟨start,hs⟩:=PathVertices.extreme_corner pk m u ep
  obtain ⟨g,act,pt⟩:=PathVertices.rank_zero_transitive m a routes start target
  have atv : g.val q=v := hs ▸ ht ▸ pt
  have h : g.val '' groupedBody m u∈push g (groupFamily T s ok m) := mem_image_of_mem _ (mem_range_self u)
  rw [act] at h
  obtain ⟨z,hz⟩:=h
  have ev : v∈corners (groupedBody m z) := by
    change groupedBody m z=(representation.motion g).toEquiv '' groupedBody m u at hz
    rw [hz,←corners_image,←atv]
    exact mem_image_of_mem _ ep
  change flat v∈(region m x).extremePoints ℝ
  by_cases e : region m x=region m z
  · rw [e];exact ev
  · have small : flat v∈(region m x ∩ region m z).extremePoints ℝ :=
      inter_extremePoints_subset_extremePoints_of_subset inter_subset_right ⟨⟨mem_image_of_mem _ inside,ev.1⟩,ev⟩
    exact isExtreme_singleton.mp ((tiling.faces x z e).trans (isExtreme_singleton.mpr small))

abbrev Members (m : S→Bool) (x : FlagLabel T s ok) := {y : FlagLabel T s ok // cluster m x y}
def sitesOf (m : S→Bool) (x : FlagLabel T s ok) := ⋃ y : Members m x, modeledSites y.val

private theorem parts {x : FlagLabel T s ok} (pk : ∀ a r,Nonempty (Packet true T a r)) :
    groupedBody m x = ⋃ y : Members m x,modeledBody y.val := by
  ext p;constructor
  · rintro ⟨z,hz,hp⟩;exact mem_iUnion.mpr ⟨⟨z,hz⟩,chamber_in_model z hp⟩
  · intro mem;obtain ⟨y,hy⟩:=mem_iUnion.mp mem
    exact (atom_subset_group pk m y.val x).mpr y.property (physical_atom pk y.val ▸ hy)

theorem grouped_sites (cv : ∀ x : FlagLabel T s ok,Convex ℝ (region m x)) (pk : ∀ a r,Nonempty (Packet true T a r))
    (tiling : PhysicalTiling (length true) (region (s:=s) (ok:=ok) m))
    (seed : ∃ (u : FlagLabel T s ok) (q : Point),q∈corners (groupedBody m u))
    (a : S) (routes : ∀ t,∃ w,PathVertices.walkAway T t w=a) (x : FlagLabel T s ok) :
    corners (groupedBody m x)=sitesOf m x := by
  have incl : sitesOf m x⊆groupedBody m x := by
    rw [parts pk];apply iUnion_mono;intro y v hv
    exact subset_convexHull ℝ _ (mem_image_of_mem flat hv)
  refine Subset.antisymm ?_ ?_
  · intro v hv
    have sub : region m x⊆convexHull ℝ (flat '' sitesOf m x) := by
      rintro _ ⟨p,⟨y,hy,inside⟩,rfl⟩
      exact convexHull_mono (image_mono (subset_iUnion (fun z : Members m x=>modeledSites z.val) ⟨y,hy⟩)) (chamber_in_model y inside)
    have convex := cv x
    have hh := sub.antisymm (convexHull_min (image_mono incl) convex)
    change flat v∈(region m x).extremePoints ℝ at hv
    rw [hh] at hv
    obtain ⟨w,hw,e⟩:=extremePoints_convexHull_subset hv
    exact flat_inj e ▸ hw
  · intro v hv
    obtain ⟨y,hy⟩:=mem_iUnion.mp hv
    exact all_sites_extreme pk tiling seed a routes x y.val (incl hv) hy

end
end SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud.all_sites_extreme
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud.grouped_sites
