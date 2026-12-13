import E01JoinedAllFacets
import E01JoinedFacetSections
import JoinedFacetE01R01W8
import JoinedFacetE01R01W256
import JoinedFacetE01R04W8
import JoinedFacetE01R04W1024
import JoinedFacetE01R05W8
import JoinedFacetE01R05W256

namespace SquareHex.MixedMoves.Marked.NativeWalls
open Set Census Census.Projective Census.Geometry SquareHex.NativeSites SquareHex.NativeSites.Physical SquareHex.NativeBelt
open FreeInventory.Variable.Polygon KleinFans Template Internal Canonical Canonical.Wedges.Spokes MaterialCloud
open Canonical.ConvexRegions.EndpointMarks Canonical.ConvexRegions.EndpointMarks.LongArchive.ShapeCount
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 65536
noncomputable section
variable {S : Type*} [Fintype S] {b : Bool} {T : Table S} {s : S} {ok : Valid b T}
theorem unmarked_model (packets : ∀ a r,Nonempty (Packet b T a r)) {m : S→Bool} (off : ∀ a,m a=false)
    (x : FlagLabel T s ok) : groupedBody m x=modeledBody x := by
  rw [←physical_atom packets x]
  refine Subset.antisymm ?_ ((atom_subset_group packets m x x).mpr .refl)
  rintro p ⟨y,path,hy⟩;refine ⟨y,?_,hy⟩
  clear hy
  induction path with
  | refl=>exact .refl
  | tail _ edge ih=>
    obtain ⟨r,eq,h⟩:=edge
    exact ih.tail ⟨r,h.elim id (fun on=>by rw [off] at on;contradiction),eq⟩

namespace E01
theorem original_sections (i : Fin 14) (x : Flags i)
    (off : erased (presentations i).table (presentations i).word x.val.1=false) :
    bodiesAt i x∩heldPlane x=(flat '' modeledBody x)∩heldPlane x := by
  fin_cases i
  · change (flat '' groupedBody (erased DevelopedE01R00W0.T 0) x)∩heldPlane x=_
    rw [unmarked_model (MixedBatch73M0S01.packets 0) (fun a=>by simp [erased])]
  · change (flat '' groupedBody (erased DevelopedE01R01W0.T 0) x)∩heldPlane x=_
    rw [unmarked_model (MixedBatch73M0S01.packets 1) (fun a=>by simp [erased])]
  · change region (erased DevelopedE01R01W8.T 8) x∩heldPlane x=_
    change erased DevelopedE01R01W8.T 8 x.val.1=false at off
    have e : erased DevelopedE01R01W8.T 8=DevelopedE01R01W8.mark := funext (fun a=>(DevelopedE01R01W8.marked_word a).symm)
    rw [e] at off ⊢
    exact FacetE01R01W8.section_correct 0 x off
  · change region (erased DevelopedE01R01W256.T 256) x∩heldPlane x=_
    change erased DevelopedE01R01W256.T 256 x.val.1=false at off
    have e : erased DevelopedE01R01W256.T 256=DevelopedE01R01W256.mark := funext (fun a=>(DevelopedE01R01W256.marked_word a).symm)
    rw [e] at off ⊢
    exact FacetE01R01W256.section_correct 0 x off
  · change (flat '' groupedBody (erased DevelopedE01R02W0.T 0) x)∩heldPlane x=_
    rw [unmarked_model (MixedBatch73M0S01.packets 2) (fun a=>by simp [erased])]
  · change (flat '' groupedBody (erased DevelopedE01R03W0.T 0) x)∩heldPlane x=_
    rw [unmarked_model (MixedBatch73M0S01.packets 3) (fun a=>by simp [erased])]
  · change (flat '' groupedBody (erased DevelopedE01R04W0.T 0) x)∩heldPlane x=_
    rw [unmarked_model (MixedBatch73M0S01.packets 4) (fun a=>by simp [erased])]
  · change region (erased DevelopedE01R04W8.T 8) x∩heldPlane x=_
    change erased DevelopedE01R04W8.T 8 x.val.1=false at off
    have e : erased DevelopedE01R04W8.T 8=DevelopedE01R04W8.mark := funext (fun a=>(DevelopedE01R04W8.marked_word a).symm)
    rw [e] at off ⊢
    exact FacetE01R04W8.section_correct 0 x off
  · change region (erased DevelopedE01R04W1024.T 1024) x∩heldPlane x=_
    change erased DevelopedE01R04W1024.T 1024 x.val.1=false at off
    have e : erased DevelopedE01R04W1024.T 1024=DevelopedE01R04W1024.mark := funext (fun a=>(DevelopedE01R04W1024.marked_word a).symm)
    rw [e] at off ⊢
    exact FacetE01R04W1024.section_correct 0 x off
  · change (flat '' groupedBody (erased DevelopedE01R05W0.T 0) x)∩heldPlane x=_
    rw [unmarked_model (MixedBatch73M0S01.packets 5) (fun a=>by simp [erased])]
  · change region (erased DevelopedE01R05W8.T 8) x∩heldPlane x=_
    change erased DevelopedE01R05W8.T 8 x.val.1=false at off
    have e : erased DevelopedE01R05W8.T 8=DevelopedE01R05W8.mark := funext (fun a=>(DevelopedE01R05W8.marked_word a).symm)
    rw [e] at off ⊢
    exact FacetE01R05W8.section_correct 0 x off
  · change region (erased DevelopedE01R05W256.T 256) x∩heldPlane x=_
    change erased DevelopedE01R05W256.T 256 x.val.1=false at off
    have e : erased DevelopedE01R05W256.T 256=DevelopedE01R05W256.mark := funext (fun a=>(DevelopedE01R05W256.marked_word a).symm)
    rw [e] at off ⊢
    exact FacetE01R05W256.section_correct 0 x off
  · change (flat '' groupedBody (erased DevelopedE01R06W0.T 0) x)∩heldPlane x=_
    rw [unmarked_model (MixedBatch73M0S01.packets 6) (fun a=>by simp [erased])]
  · change (flat '' groupedBody (erased DevelopedE01R07W0.T 0) x)∩heldPlane x=_
    rw [unmarked_model (MixedBatch73M0S01.packets 7) (fun a=>by simp [erased])]

theorem every_supporting_facet (i : Fin 14) (x : Flags i) {l : R4} (fac : FacetPlane (bodiesAt i x) l) :
    ∃ y : Flags i,cluster (erased (presentations i).table (presentations i).word) x y ∧
      (bodiesAt i x∩{z | affineRow l z=0})=(flat '' modeledBody y)∩heldPlane y := by
  let P:=presentations i
  obtain ⟨y,path,off,plane⟩:=all_facet_planes P.packets P.symmetric P.supports x (original_components i x).1 fac
  refine ⟨y,path,?_⟩
  change region _ x∩_ =_
  rw [same_region P.packets P.symmetric path,show {z | affineRow l z=0}=heldPlane y from Set.ext plane]
  exact original_sections i y off
end E01
end
end SquareHex.MixedMoves.Marked.NativeWalls
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.unmarked_model
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.original_sections
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.every_supporting_facet
