import MarkedMaterialAtomRecovery
import E04WordFourChecks
import E04FiveRealizedClasses

namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites SquareHex.KleinNearest
open FreeInventory.Variable.Polygon KleinFans Template Internal Canonical MaterialCloud
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

abbrev marks := ConvexRegions.EndpointMarks.erased T 4
theorem literal_mask : marks=mask := funext fun i=>(mark_exact i).symm
abbrev cells := region (s:=0) (ok:=valid) marks
abbrev family := bodyFamily cells
abbrev packets := MixedBatch73M0S04.packets 3
abbrev routes (i : Fin 66) := (⟨away i,away_ok i⟩ : ∃ w,PathVertices.walkAway T i w=0)

theorem support : supportedCuts (s:=0) (ok:=valid) marks := by
  rw [literal_mask];exact section_supports packets arithmetic codes closure sectionCheck
theorem physical : PhysicalTiling (length true) cells := by
  change PhysicalTiling _ (region marks)
  rw [literal_mask]
  exact tiling_of_sections packets arithmetic codes closure sectionCheck symmetric 0 routes

private theorem seed : ∃ (u : A.Label) (q : Point),q∈corners (groupedBody mask u) := by
  let x:=A.rootLabel
  have inner : ∀ a r,T.tag a=0 → r≠3 → T.tag (T.next a r)=0 := by rw [table_eq];decide +kernel
  have off : ∀ a,T.tag a=0 → mask a=false := by rw [table_eq];decide +kernel
  have paths (y : A.Label) (p : cluster mask x y) : T.tag y.val.1=0 ∧ A.residue 3 x y := by
    induction p with
    | refl => exact ⟨by decide +kernel,.refl⟩
    | tail _ e ih =>
      obtain ⟨r,rfl,allow⟩:=e
      have ne := allow.resolve_right (by rw [off _ ih.1];decide)
      exact ⟨inner _ _ ih.1 ne,ih.2.tail ⟨r,ne,rfl⟩⟩
  have single : groupedBody mask x=modeledBody x := by
    rw [←physical_atom packets]
    refine Subset.antisymm ?_ ((atom_subset_group packets mask x x).mpr .refl)
    rintro p ⟨y,hy,hp⟩;exact ⟨y,(paths y hy).2,hp⟩
  refine ⟨x,KleinFans.corner 0 x,?_⟩
  rw [single,(AtomicPhysical.atom_recovered x).1]
  exact vertex_site x

theorem per_cell (x : A.Label) : (corners (groupedBody marks x)).Finite ∧
    recovered (groupedBody marks x)=modeledBody '' {y : A.Label | cluster marks x y} := by
  rw [literal_mask]
  exact certified_recovery packets arithmetic codes closure sectionCheck sphereCheck symmetric seed 0 routes x

theorem literal_family : family=groupFamily T 0 valid marks := by
  unfold family bodyFamily groupFamily
  exact congrArg range (funext fun x => flat_inj.preimage_image (groupedBody marks x))

theorem recovered_family : allRecovered family=modelFamily T 0 valid := by
  rw [literal_family]
  ext B
  constructor
  · intro h
    obtain ⟨_,⟨x,rfl⟩,member⟩:=mem_iUnion₂.mp h
    obtain ⟨y,_,rfl⟩:=(per_cell x).2 ▸ member
    exact mem_range_self y
  · rintro ⟨x,rfl⟩
    exact mem_iUnion₂.mpr ⟨_,mem_range_self x,(per_cell x).2.symm ▸ ⟨x,Relation.ReflTransGen.refl,rfl⟩⟩

theorem recover_motion (g : GroupOfMotions) {N : Set (Set Point)} (h : push g family=N) :
    push g (modelFamily T 0 valid)=allRecovered N := by
  rw [←recovered_family]
  change (fun B : Set Point=>(representation.motion g).toEquiv '' B) '' allRecovered family=_
  rw [all_recovered_image (representation.motion g) _ ?_,←h]
  · rfl
  · rw [literal_family];rintro _ ⟨x,rfl⟩;exact (per_cell x).1

/-- Comparison with any marked development for which the underlying atoms
have independently been recovered from the whole unmarked family. -/
theorem transporter {U : Type*} [Fintype U] {Y : Table U} {u : U} {oy : Valid true Y} {n : U→Bool}
    (py : ∀ a r, Nonempty (Packet true Y a r)) (sn : erasedSymmetric (V:=Y) n)
    (cy : supportedCuts (s:=u) (ok:=oy) n)
    (ry : allRecovered (groupFamily Y u oy n)=modelFamily Y u oy) (g : GroupOfMotions) :
    push g family=groupFamily Y u oy n ↔ ∃ y : FlagLabel Y u oy,
      g.val=(representation.motion (rootMotion A.rootLabel y)).toEquiv ∧
      ∃ ps,shortChecks T Y marks n 0 y.val.1 ps := by
  constructor
  · intro h
    have atoms:=(recover_motion g h).trans ry
    let f:=representation.motion g
    let F:=recoverCloud f packets py (cloud_of_bodies f atoms)
    rw [literal_family] at h
    have sm : erasedSymmetric (V:=T) marks := literal_mask.symm ▸ symmetric
    have bits (z : A.Label) : marks z.val.1=n (F.labels z).val.1 := by
      have re:=F.common marks n h z (A.cross z 3)
      rw [F.crosses] at re
      exact Bool.eq_iff_iff.mpr ((bit_iff_common packets marks sm support z).trans
        (re.trans (bit_iff_common py n sn cy (F.labels z)).symm))
    exact ⟨F.labels A.rootLabel,pins_placement F A.rootLabel,F.short marks n bits A.rootLabel⟩
  · rintro ⟨y,pose,_,checks⟩
    rw [literal_family];unfold push;rw [pose];exact short_transports_unions marks n A.rootLabel y checks

end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour.physical
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour.per_cell
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour.recovered_family
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour.recover_motion
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour.transporter
