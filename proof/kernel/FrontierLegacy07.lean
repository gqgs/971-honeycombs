import FrontierLegacyView
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.L07
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def reference : Small.Reference := .inr 3
def B : Packed.Codes := ⟨0x6001800000003000c00000080020204081040800200080810204100040018306001800000000,0x448d2254c9d42954ad0a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0x2854f1f4c9ce9c264902150a52a4224078e122152b4688d9a32603860a10b961a3058a0200182,0x529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0x54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩
abbrev packed := B.table 44
def mask (a : Fin 44) := (0x300c000:Nat).testBit (Packed.digit 0x56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 a.val)
theorem tab : ((Small.rep 3).T)=packed := by
  have t : ∀ a,((Small.rep 3).T).tag a=packed.tag a := by decide +kernel
  have e : ∀ a r,((Small.rep 3).T).next a r=packed.next a r := by decide +kernel
  exact congrArg₂ Table.mk (funext t) (funext fun a=>funext (e a))
theorem bits : ((Small.rep 3).mask)=mask := funext (by decide +kernel : ∀ a,((Small.rep 3).mask) a=mask a)
theorem conn : Connected packed := by
  apply connected_of_parents packed 0 (fun a=>Packed.digit 0x122850b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val) (fun a=>⟨Packed.digit 0x20c0830408181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩)
  · decide +kernel
  · decide +kernel
def view : LegacyView (Small.refBody reference) 7 where
  size := 44
  root := 0
  T := (Small.rep 3).T
  mark := (Small.rep 3).mask
  ok := (Small.rep 3).valid
  packet := (Small.rep 3).packet
  symmetric := (Small.rep 3).geometry.sym
  walls := (Small.rep 3).geometry.walls
  recover := (Small.rep 3).geometry.intrinsic
  physicalEq := rfl
  connected := by rw [tab];exact conn
  decoder := by rw [tab,bits];exact readFull B 44 raw007 0x56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 0x300c000 0x56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.L07
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.L07.view
