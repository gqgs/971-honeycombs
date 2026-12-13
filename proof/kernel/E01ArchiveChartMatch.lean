import E01ArchivedPrototypeMetric
import MixedFlagMotions

namespace SquareHex.E01Mass.Centered
open Set Census.Geometry Census.Geometry.Orientation SquareHex.KleinNearest
open FreeInventory.Variable.Polygon
noncomputable section

private theorem length_eq : edgeCosh=MixedMoves.length true := by
  norm_num [edgeCosh,MixedMoves.length,MixedMoves.rad,MixedMoves.den]
private theorem norm_eq (p : Point) : normalized p=unitLift p := by
  funext l;fin_cases l <;> rfl

abbrev modelLabel (k : Key) := {i : Id // i∈model k}
def index (k : Key) (i : modelLabel k) : NativeSites.ModelIndex (solid k) :=
  ⟨root k i,by rw [←(source_shell k).1];exact Finset.mem_image.mpr ⟨i.val,List.mem_toFinset.mpr i.property,rfl⟩⟩
theorem index_bijective (k : Key) : Function.Bijective (index k) := by
  constructor
  · intro i j e
    apply Subtype.ext
    exact (source_shell k).2 i i.property j j.property (congrArg Subtype.val e)
  · rintro ⟨v,hv⟩
    rw [←(source_shell k).1] at hv
    obtain ⟨i,hi,id⟩:=Finset.mem_image.mp hv
    exact ⟨⟨i,List.mem_toFinset.mp hi⟩,Subtype.ext id⟩

private theorem ordered_codes : ∀ k j,root k (basisId j)=MixedMoves.siteCode (tag k) j := by decide +kernel
def oldVertex (k : Key) (i : modelLabel k) : Point :=
  NativeSites.prototypePoint (solid k) (MixedMoves.length true) (index k i)

/-- One actual ambient motion matches all model sites, the four ordered
archive flag sites, the whole body, and the normalized material readings.
The destination uses the original prototype and flag definitions. -/
theorem archive_chart (k : Key) : ∃ g : Motion,
    (∀ i : modelLabel k,g.toEquiv (placement k i)=oldVertex k i) ∧
    (∀ j,g.toEquiv (placement k (basisId j))=MixedMoves.site true (tag k) j) ∧
    g.toEquiv '' body (proto k)=flat ⁻¹' NativeSites.prototypeBody (solid k) (MixedMoves.length true) ∧
    ∀ i∈material k,unitLift (g.toEquiv (placement k i))=
      MixedMoves.combine (coefficient (code i)) (MixedMoves.frame true (tag k)) := by
  obtain ⟨g,hg⟩:=finite_congruence (fun i : modelLabel k=>placement k i) (oldVertex k) (by
    intro i j;rw [prototype_metric i.property j.property,length_eq]
    exact (NativeSites.prototype_metric (MixedMoves.edge_positive true) _ (index k i) (index k j)).symm)
  have frame (j) : g.toEquiv (placement k (basisId j))=MixedMoves.site true (tag k) j := by
    rw [hg ⟨basisId j,frame_columns.2 k j⟩]
    unfold oldVertex MixedMoves.site
    congr 1
    exact Subtype.ext (ordered_codes k j)
  have sites : g.toEquiv '' proto k=range (NativeSites.prototypePoint (solid k) (MixedMoves.length true)) := by
    ext p;constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
      exact ⟨index k ⟨i,hi⟩,(hg ⟨i,hi⟩).symm⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨i,rfl⟩:=(index_bijective k).2 j
      exact ⟨_,mem_image_of_mem _ i.property,hg i⟩
  have finite : (proto k).Finite := (Set.toFinite {i : Id | i∈model k}).image _
  refine ⟨g,hg,frame,?_,?_⟩
  · rw [body_image g finite,sites];rfl
  · intro i hi
    have cols:=frame_expansion hi
    simp only [norm_eq] at cols
    rw [←NativeSites.motion_lift,cols,map_sum]
    simp only [map_smul,NativeSites.motion_lift,frame,MixedMoves.combine,MixedMoves.frame]

end
end SquareHex.E01Mass.Centered
#print axioms SquareHex.E01Mass.Centered.index_bijective
#print axioms SquareHex.E01Mass.Centered.archive_chart
