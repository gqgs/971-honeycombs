import E01RegisteredOrbit
import MixedPhysicalAtoms

namespace SquareHex.E01Mass.Centered.Seams
open Set Census.Geometry SquareHex.MixedMoves SquareHex.MixedMoves.Marked SquareHex.MixedMoves.Template
open SquareHex.MixedMoves.Internal SquareHex.KleinNearest SquareHex.MixedMoves.KleinFans

noncomputable section

private theorem calibrated_model (k : Key) :
    (calibration k).toEquiv '' proto k=modelPoints true (tag k) := by
  ext p;constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨index k ⟨i,hi⟩,((archive_chart k).choose_spec.1 ⟨i,hi⟩).symm⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩:=(index_bijective k).2 j
    exact ⟨_,mem_image_of_mem _ i.property,(archive_chart k).choose_spec.1 i⟩

theorem tracked_vertices {w s} (x : OldFlag w s) (z : Flag w x.val.1)
    {y : OldFlag w s} (h : Tracks x z.val y) :
    (oldPose x).toEquiv '' (atFlag z).vertices=modeledSites y := by
  unfold modeledSites
  rw [h.1]
  change (oldPose x).toEquiv '' ((atFlag z).move.toEquiv '' proto (atState w z.val.1))=
    (oldPose y).toEquiv '' modelPoints true (tag (atState w z.val.1))
  rw [←calibrated_model,image_image,image_image]
  apply image_congr
  intro p _
  exact (h.2 ((calibration _).toEquiv p)).symm

theorem tracked_atom {w s} (x : OldFlag w s) (z : Flag w x.val.1) {y : OldFlag w s}
    (h : Tracks x z.val y) : (oldPose x).toEquiv '' body (atFlag z).vertices=modeledBody y := by
  have sm : (proto (atFlag z).key).Finite := (Set.toFinite {i : Id | i∈model (atFlag z).key}).image _
  have fin : (atFlag z).vertices.Finite:=sm.image _
  rw [body_image (oldPose x) fin,tracked_vertices x z h];rfl

theorem placed_atoms {w s} (x : OldFlag w s) :
    (fun B : Set Point=>(oldPose x).toEquiv '' B) '' reachedAtoms w x.val.1 =
      modeledBody '' {y : OldFlag w s | Owner x y} := by
  ext B;constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    obtain ⟨y,hy,seen⟩:=orbit_to_owner x z
    exact ⟨y,hy,(tracked_atom x z seen).symm⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,seen⟩:=owner_to_orbit hy
    exact ⟨_,mem_range_self z,tracked_atom x z seen⟩

/-- The old development's actual union of closed Klein flag tetrahedra, with
the initial flag's pose explicitly restored. The only input is the original
rank-deleted residue packet API for the row. -/
theorem grouped_is_placed {w s} (x : OldFlag w s)
    (packets : ∀ a r,Nonempty (Packet true (rowTable w) a r)) :
    groupedBody (ownerBit w) x=(oldPose x).toEquiv '' reachedUnion w x.val.1 := by
  ext p;constructor
  · rintro ⟨y,hy,hit⟩
    have atom : p∈atomicBody y:=⟨y,.refl,hit⟩
    rw [physical_atom packets] at atom
    obtain ⟨z,seen⟩:=owner_to_orbit hy
    rw [←tracked_atom x z seen] at atom
    obtain ⟨q,hq,rfl⟩:=atom
    exact ⟨q,mem_iUnion.mpr ⟨z,hq⟩,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨z,hz⟩:=mem_iUnion.mp hq
    obtain ⟨y,hy,seen⟩:=orbit_to_owner x z
    apply (atom_subset_group packets _ y x).mpr hy
    rw [physical_atom packets,←tracked_atom x z seen]
    exact mem_image_of_mem _ hz

/-- Convexity transfers through the initial projective change of Klein chart.
This proof transports finite geodesic hulls, so no Euclidean linearity of a
Klein motion is assumed. -/
theorem transfer_convex {w s} (x : OldFlag w s)
    (packets : ∀ a r,Nonempty (Packet true (rowTable w) a r))
    (cv : Convex ℝ (flat '' groupedBody (ownerBit w) x)) :
    reachedUnion w x.val.1=body (reachedSites w x.val.1) := by
  let g:=oldPose x
  let S:=reachedSites w x.val.1
  let U:=reachedUnion w x.val.1
  have vertices : S⊆U := by
    intro p hp;obtain ⟨z,hz⟩:=mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨z,subset_convexHull ℝ _ (mem_image_of_mem _ hz)⟩
  have sub : U⊆body S := by
    intro p hp;obtain ⟨z,hz⟩:=mem_iUnion.mp hp
    exact convexHull_mono (image_mono (subset_iUnion _ z)) hz
  refine sub.antisymm ?_
  have finite:= (reached_hull w x.val.1).1
  have cv' : Convex ℝ (flat '' (g.toEquiv '' U)) := by rwa [←grouped_is_placed x packets]
  have lifted : body (g.toEquiv '' S)⊆g.toEquiv '' U := by
    intro q hq
    obtain ⟨v,hv,id⟩:=convexHull_min (image_mono (image_mono vertices)) cv' hq
    exact flat_inj id ▸ hv
  rw [←body_image g finite] at lifted
  exact (image_subset_image_iff g.toEquiv.injective).mp lifted

theorem grouped_recovery {w s} (x : OldFlag w s)
    (packets : ∀ a r,Nonempty (Packet true (rowTable w) a r))
    (cv : Convex ℝ (flat '' groupedBody (ownerBit w) x)) :
    recovered (groupedBody (ownerBit w) x)=modeledBody '' {y : OldFlag w s | Owner x y} := by
  have fill:=transfer_convex x packets cv
  have convex : Convex ℝ (flat '' reachedUnion w x.val.1) := by
    rw [fill,flat_body];apply convex_convexHull
  have recovery:=recovered_retained w x.val.1 convex
  have fin : (corners (reachedUnion w x.val.1)).Finite := by
    rw [recovery.1];exact (reached_hull w x.val.1).1
  rw [grouped_is_placed x packets,←recovered_image _ _ fin,recovery.2,placed_atoms]

end
end SquareHex.E01Mass.Centered.Seams
#print axioms SquareHex.E01Mass.Centered.Seams.tracked_vertices
#print axioms SquareHex.E01Mass.Centered.Seams.tracked_atom
#print axioms SquareHex.E01Mass.Centered.Seams.placed_atoms
#print axioms SquareHex.E01Mass.Centered.Seams.grouped_is_placed
#print axioms SquareHex.E01Mass.Centered.Seams.transfer_convex
#print axioms SquareHex.E01Mass.Centered.Seams.grouped_recovery
