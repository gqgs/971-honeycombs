import E04RecoveredOwnership
import E04Word8192Checks

namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.Word8192
open Set Census Census.Geometry SquareHex.KleinNearest Canonical KleinFans Template Internal MaterialCloud
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 350000

abbrev marks := ConvexRegions.EndpointMarks.erased T 8192
theorem literal_mask : marks=mask := funext fun a=>(mark_exact a).symm

private theorem seed : ∃ (u : A.Label) (q : Point),q∈corners (groupedBody mask u) := by
  obtain ⟨x,hx⟩:=reached A.rootLabel (route 4)
  have ha : x.val.1=4 := hx.trans (route_ok 4)
  have fresh : T.tag x.val.1≠0 := by rw [ha,table_eq];decide +kernel
  have off : ∀ a,T.tag a≠0 → mask a=false := by rw [table_eq];decide +kernel
  have stay : ∀ a r,T.tag a≠0 → r≠3 ∨ mask a=true → T.tag (T.next a r)≠0 := by
    rw [table_eq];decide +kernel
  have ag:=component_agreement (n:=fun _=>false) (fun a=>T.tag a≠0) off stay x fresh
  refine ⟨x,KleinFans.corner 0 x,?_⟩
  rw [ag.2,unmarked_model WordFour.packets (fun _=>rfl),(AtomicPhysical.atom_recovered x).1]
  exact vertex_site x

theorem realized : Realized mask := by
  have walls:=section_supports (s:=0) (ok:=valid) WordFour.packets arithmetic codes closure sectionCheck
  exact ⟨symmetric,walls,tiling_of_sections WordFour.packets arithmetic codes closure sectionCheck symmetric 0 WordFour.routes,
    retained_section WordFour.packets P arithmetic codes closure sectionCheck symmetric walls,
    certified_recovery WordFour.packets arithmetic codes closure sectionCheck sphereCheck symmetric seed 0 WordFour.routes⟩

end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.Word8192
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.Word8192.realized
