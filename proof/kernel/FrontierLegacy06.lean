import FrontierLegacyView
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.L06
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def reference : Small.Reference := .inr 2
def B : Packed.Codes := ⟨0x1800600003000c00000080020204081040800200080810204100040018306001800000000,0x4c9522344ad529509d0a03e78e9c3668c982e58a9426488901e3868c16284090a103860200182,0x4c7cf1528ace9c26490a054a52a4224078e12214274688d9a32603860a10b961a3058a0200182,0x50a93ab528d2a24c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0x56a55275099225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩
abbrev packed := B.table 44
def mask (a : Fin 44) := (0x300c000:Nat).testBit (Packed.digit 0x56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 a.val)
theorem tab : ((Small.rep 2).T)=packed := by
  have t : ∀ a,((Small.rep 2).T).tag a=packed.tag a := by decide +kernel
  have e : ∀ a r,((Small.rep 2).T).next a r=packed.next a r := by decide +kernel
  exact congrArg₂ Table.mk (funext t) (funext fun a=>funext (e a))
theorem bits : ((Small.rep 2).mask)=mask := funext (by decide +kernel : ∀ a,((Small.rep 2).mask) a=mask a)
theorem conn : Connected packed := by
  apply connected_of_parents packed 0 (fun a=>Packed.digit 0x162c50a1228509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val) (fun a=>⟨Packed.digit 0x40c0830208181060410206081820604181020418206081820608181060410206081820600180 a.val % 4,Nat.mod_lt _ (by decide)⟩)
  · decide +kernel
  · decide +kernel
def view : LegacyView (Small.refBody reference) 6 where
  size := 44
  root := 0
  T := (Small.rep 2).T
  mark := (Small.rep 2).mask
  ok := (Small.rep 2).valid
  packet := (Small.rep 2).packet
  symmetric := (Small.rep 2).geometry.sym
  walls := (Small.rep 2).geometry.walls
  recover := (Small.rep 2).geometry.intrinsic
  physicalEq := rfl
  connected := by rw [tab];exact conn
  decoder := by rw [tab,bits];exact readFull B 44 raw006 0x56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 0x300c000 0x56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.L06
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.L06.view
