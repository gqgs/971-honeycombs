import MarkedPhysicalCornerRecovery
import MarkedMaterialSphereTest

namespace SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites SquareHex.KleinNearest
open FreeInventory.Variable.Polygon KleinFans Template Internal Canonical
open private material_matches from E01JoinedFacetSections
open private reverse_path from NativeDevelopedConvexBody
open private parts from MarkedPhysicalCornerRecovery
noncomputable section
variable {S : Type*} [Fintype S] {T : Table S} {s : S} {ok : Valid true T} {m : S→Bool}
variable {k : Nat} {D : Book k} {P : Points S k} {letter : S→I4→Fin 22}

omit [Fintype S] in
theorem vertex_site (y : FlagLabel T s ok) : corner 0 y∈modeledSites y := by
  rw [KleinFans.corner,material_vertex]
  exact mem_image_of_mem _ (mem_range_self _)

theorem certified_recovery (pk : ∀ a r,Nonempty (Packet true T a r)) (ar : D.Correct true)
    (codes : ∀ a r,letter a r=code true T a r) (check : P.Check D T m letter)
    (test : SectionCheck P D true T m) (spheres : SphereCheck P D true T)
    (sym : erasedSymmetric (V:=T) m) (seed : ∃ (u : FlagLabel T s ok) (q : Point),q∈corners (groupedBody m u))
    (a : S) (routes : ∀ t,∃ w,PathVertices.walkAway T t w=a) (x : FlagLabel T s ok) :
    (corners (groupedBody m x)).Finite ∧
      recovered (groupedBody m x)=modeledBody '' {y : FlagLabel T s ok | cluster m x y} := by
  have walls:=section_supports (s:=s) (ok:=ok) pk ar codes check test
  have cv:=convex_group pk sym walls
  have tiling:=tiling_of_sections (s:=s) (ok:=ok) pk ar codes check test sym a routes
  have vertices:=grouped_sites cv pk tiling seed a routes x
  let I:=Members m x
  let root : I:=⟨x,.refl⟩
  let atom (i : I) := modeledSites i.val
  let K:=groupedBody m x
  have inc (i : I) : atom i⊆corners K := by rw [vertices];exact subset_iUnion _ i
  have ne (i : I) : (atom i).Nonempty := ⟨_,vertex_site i.val⟩
  have small:=finite_component (s:=s) (ok:=ok) P ar codes check x
  letI : Finite I := small.to_subtype
  have fin : (corners K).Finite := by
    rw [vertices];apply finite_iUnion;intro i
    exact (model_points_finite true _).image _
  have miss (i : I) (z) (mem : z∈corners K) (no : z∉atom i) : level i.val<pairing (observer i.val) z := by
    rw [vertices] at mem
    obtain ⟨j,_,⟨p,rfl⟩,rfl⟩:=mem_iUnion.mp mem
    obtain ⟨t,ht⟩:=test.1 j.val.val.1 p
    have path:=((reverse_path sym) i.property).trans j.property
    obtain ⟨v,hv⟩:=capture P ar codes check path t
    have lift_eq:=hv.trans (material_matches j.val ht)
    rcases spheres _ v with ⟨den,pos⟩|⟨q,hq⟩
    · exact outside_level i.val lift_eq den pos
    · have eq:=inject_lift (lift_eq.symm.trans (material_matches i.val hq))
      apply False.elim;apply no
      change siteAt j.val p∈modeledSites i.val
      rw [eq];exact mem_image_of_mem _ (mem_range_self q)
  have interior (i : I) : (interior (convexHull ℝ (flat '' atom i))).Nonempty := by
    rw [←flat_hull]
    exact AtomicPhysical.whole_model pk i.val ▸ region_full (fun _=>false) i.val
  have cover : convexHull ℝ (flat '' corners K) ⊆ ⋃ i : I,convexHull ℝ (flat '' atom i) := by
    have into : flat '' corners K⊆region m x := by rintro _ ⟨p,hp,rfl⟩;exact hp.1
    apply (convexHull_min into (cv x)).trans
    change flat '' groupedBody m x⊆_
    rw [parts pk,image_iUnion]
    exact iUnion_mono (fun i=>(flat_hull (modeledSites i.val)).le)
  have answer:=recovered_of_tests K atom (fun i=>observer i.val) (fun i=>level i.val)
    fin ((ne root).mono (inc root)) ne inc (fun i _ h=>own_level i.val h) miss interior cover
  exact ⟨fin,answer.symm.trans (by ext B;exact ⟨fun ⟨i,h⟩=>⟨i.val,i.property,h⟩,fun ⟨y,hy,h⟩=>⟨⟨y,hy⟩,h⟩⟩)⟩

end
end SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud.vertex_site
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud.certified_recovery
