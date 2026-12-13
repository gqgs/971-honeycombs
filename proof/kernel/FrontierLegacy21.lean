import FrontierLegacyView
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.L21
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def reference : Small.Reference := .inl (.inl (.inr 2))
def B : Packed.Codes := ⟨0x600180000c0030000180060000004001010204082040000202041000404082000010004040810208002000c183000c00000000030600000,0x20c07ef9ebc76e9cb86ed9ab466c592e5ac17aa52b15a750992a446890a03e78e9c363c811244ca152c5cc19343868c16284880e182840608080,0x20b05e80fb75cb4d1978952182ec98c07eedd1e3a58a8e1a99b35284c23e7ab158c16e5c3466a94a3442848304a139c36488880e04021203c305,0x1f407b05fb976e1e3a68d99b76ac173258c552f50b53ab529532348851203c7ce1d3660b1a28649172054793223050e103430b0a243830804100,0x20bf80f5f3c74edc396ed5b3368c592f60b572b58a55275099225448d09f4074f1b3864d173054b13284490f203470b18245071014304040c001⟩
abbrev packed := B.table 66
def mask (a : Fin 66) := (0x1080000000000000:Nat).testBit (Packed.digit 0x20c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 a.val)
theorem tab : (E04.fast)=packed := by
  have t : ∀ a,(E04.fast).tag a=packed.tag a := by decide +kernel
  have e : ∀ a r,(E04.fast).next a r=packed.next a r := by decide +kernel
  exact congrArg₂ Table.mk (funext t) (funext fun a=>funext (e a))
theorem bits : (E04.FourWords.color 2)=mask := funext (by decide +kernel : ∀ a,(E04.FourWords.color 2) a=mask a)
theorem conn : Connected packed := by
  apply connected_of_parents packed 0 (fun a=>Packed.digit 0x60b142c506101c2860e244060e2c50a1224408101c3870c284880e1828a12203860a102850c183060a142040618285081018304080840608080 a.val) (fun a=>⟨Packed.digit 0x103020c0820608083040c1010608103000c080020408102081820604083040c10302001800608103040c0830208103040c103040c0820608180 a.val % 4,Nat.mod_lt _ (by decide)⟩)
  · decide +kernel
  · decide +kernel
def view : LegacyView (Small.refBody reference) 21 where
  size := 66
  root := 0
  T := E04.T
  mark := E04.FourWords.literal 2
  ok := E04.valid
  packet := E04.WordFour.packets
  symmetric := (E04.FourWords.realized 2).sym
  walls := (E04.FourWords.realized 2).support
  recover := (E04.FourWords.realized 2).intrinsic
  physicalEq := rfl
  connected := by rw [E04.table_eq,tab];exact conn
  decoder := by rw [E04.table_eq,E04.FourWords.binding,tab,bits];exact readFull B 66 raw021 0x20c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 0x1080000000000000 0x20c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.L21
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.L21.view
