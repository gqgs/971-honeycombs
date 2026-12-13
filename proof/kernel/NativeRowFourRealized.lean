import NativeRowFourSteps00
import NativeRowFourSteps11
import NativeRowFourSteps22
import NativeRowFourSteps33
import NativeRowFourSteps44
import NativeRowFourSteps55
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Four
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem closure : P.Check D T mask (code true T) := by
  rw [table_eq]
  refine ⟨fun a j=>E04.WordFour.closure.1 (read a) j,?_⟩
  intro a;change stepCheck a;fin_cases a
  · exact step0
  · exact step1
  · exact step2
  · exact step3
  · exact step4
  · exact step5
  · exact step6
  · exact step7
  · exact step8
  · exact step9
  · exact step10
  · exact step11
  · exact step12
  · exact step13
  · exact step14
  · exact step15
  · exact step16
  · exact step17
  · exact step18
  · exact step19
  · exact step20
  · exact step21
  · exact step22
  · exact step23
  · exact step24
  · exact step25
  · exact step26
  · exact step27
  · exact step28
  · exact step29
  · exact step30
  · exact step31
  · exact step32
  · exact step33
  · exact step34
  · exact step35
  · exact step36
  · exact step37
  · exact step38
  · exact step39
  · exact step40
  · exact step41
  · exact step42
  · exact step43
  · exact step44
  · exact step45
  · exact step46
  · exact step47
  · exact step48
  · exact step49
  · exact step50
  · exact step51
  · exact step52
  · exact step53
  · exact step54
  · exact step55
  · exact step56
  · exact step57
  · exact step58
  · exact step59
  · exact step60
  · exact step61
  · exact step62
  · exact step63
  · exact step64
  · exact step65
theorem realized (s : Fin 66) : Evidence T s valid marks := by
  rw [bind]
  let A:=registered true T s valid
  obtain ⟨x,hx⟩:=reached A.rootLabel ((E04.away s).map Fin.succ)
  have root : x.val.1=0 := hx.trans (to_zero s)
  have seed:=seed_of_intact pk intact off stay x (root ▸ (by decide +kernel : intact 0))
  exact evidence_of_cloud pk E04.WordFour.arithmetic (fun _ _=>rfl) closure
    (pull_section read tags bits E04.WordFour.sectionCheck) (pull_spheres read tags E04.WordFour.sphereCheck) sym seed 0
    (fun a=>⟨_,routes a⟩)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Four
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Four.closure
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Four.realized
