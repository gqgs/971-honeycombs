import MixedPhysicalAtoms

/-! For physical atomic developments no native grouping or retention test is
required. For native coarsenings, checking only the measured material vertices
of each component suffices for the retained-facet support predicate. -/
namespace SquareHex.MixedMoves.Marked
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal FreeInventory.Variable.Polygon
noncomputable section
variable {S U : Type*} {b : Bool} {V : Table S} {Y : Table U} {s : S} {u : U}
    {ok : Valid b V} {oy : Valid b Y}

theorem atomic_motion_iff [Fintype S] [Fintype U]
    (pv : ∀ a r,Nonempty (Packet b V a r)) (py : ∀ a r,Nonempty (Packet b Y a r))
    (x : FlagLabel V s ok) (g : Motion) :
    (fun A : Set Point=>g.toEquiv '' A) '' modelFamily V s ok=modelFamily Y u oy ↔
      ∃ y : FlagLabel Y u oy,g.toEquiv=(representation.motion (rootMotion x y)).toEquiv ∧
        ∃ pairs,shortChecks V Y (fun _=>false) (fun _=>false) x.val.1 y.val.1 pairs := by
  constructor
  · intro bodies
    let F := recoverCloud g pv py (cloud_of_bodies g bodies)
    exact ⟨F.labels x,pins_placement F x,F.short _ _ (fun _=>rfl) x⟩
  · rintro ⟨y,eq,ps,h⟩
    obtain ⟨F,_,_⟩ := realize_short pv py (fun _=>false) (fun _=>false) x y h
    have single (z : FlagLabel V s ok) : g.toEquiv '' modeledBody z=modeledBody (F.labels z) := by
      rw [eq,←physical_atom pv,←physical_atom py]
      exact F.atoms z
    ext A; constructor
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩; exact ⟨F.labels z,(single z).symm⟩
    · rintro ⟨w,rfl⟩; obtain ⟨z,rfl⟩ := F.labels.surjective w
      exact ⟨_,mem_range_self z,single z⟩

theorem supported_iff_vertex_signs [Finite S] (packets : ∀ a r,Nonempty (Packet b V a r)) (m : S→Bool) :
    supportedCuts (b:=b) (s:=s) (ok:=ok) m ↔ ∀ x : FlagLabel V s ok,m x.val.1=false →
      ∀ y,cluster m x y → ∀ v∈modeledSites y,0≤(atLabel x).form 3 (sectionMap (flat v)) := by
  constructor
  · intro supports x kept y path v site
    apply supports x kept
    apply (atom_subset_group packets m y x).mpr path
    rw [physical_atom packets]
    exact subset_convexHull ℝ _ (mem_image_of_mem flat site)
  · rintro signs x kept p ⟨y,path,inside⟩
    let l := ((atLabel x).form 3).toAffineMap.comp sectionMap
    have sites : flat '' modeledSites y⊆l ⁻¹' Ici 0 := by
      rintro _ ⟨v,mem,rfl⟩; exact signs x kept y path v mem
    exact convexHull_min sites ((convex_Ici (0:ℝ)).affine_preimage l) (chamber_in_model y inside)

end
end SquareHex.MixedMoves.Marked
#print axioms SquareHex.MixedMoves.Marked.atomic_motion_iff
#print axioms SquareHex.MixedMoves.Marked.supported_iff_vertex_signs
