import E04W8192Points00
import E04W8192Points04
import E04W8192Points08
import E04W8192Points12
import E04W8192Points16
import E04W8192Points20
import E04W8192Points24
import E04W8192Points28
import E04W8192Points32
import E04W8192Points36
import E04W8192Points40
import E04W8192Points44
import E04W8192Points48
import E04W8192Points52
import E04W8192Points56
import E04W8192Points60
import E04W8192Points64
namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.Word8192
open Set Census Census.Geometry KleinFans Template Internal Canonical MaterialCloud
open Canonical.ConvexRegions.ReturnCodes
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem allGood (a : Fin 66) : Good a := by
  fin_cases a
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9
  · exact good10
  · exact good11
  · exact good12
  · exact good13
  · exact good14
  · exact good15
  · exact good16
  · exact good17
  · exact good18
  · exact good19
  · exact good20
  · exact good21
  · exact good22
  · exact good23
  · exact good24
  · exact good25
  · exact good26
  · exact good27
  · exact good28
  · exact good29
  · exact good30
  · exact good31
  · exact good32
  · exact good33
  · exact good34
  · exact good35
  · exact good36
  · exact good37
  · exact good38
  · exact good39
  · exact good40
  · exact good41
  · exact good42
  · exact good43
  · exact good44
  · exact good45
  · exact good46
  · exact good47
  · exact good48
  · exact good49
  · exact good50
  · exact good51
  · exact good52
  · exact good53
  · exact good54
  · exact good55
  · exact good56
  · exact good57
  · exact good58
  · exact good59
  · exact good60
  · exact good61
  · exact good62
  · exact good63
  · exact good64
  · exact good65
theorem closure : P.Check D T mask letters := by rw [table_eq];exact ⟨fun a=>(allGood a).1,fun a=>(allGood a).2.1⟩
theorem sectionCheck : SectionCheck P D true T mask := by rw [table_eq];exact ⟨fun a=>(allGood a).2.2.1,fun a=>(allGood a).2.2.2.1⟩
theorem sphereCheck : SphereCheck P D true T := by rw [table_eq];exact fun a=>(allGood a).2.2.2.2
end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.Word8192
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.Word8192.closure
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.Word8192.sectionCheck
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E04.Word8192.sphereCheck
