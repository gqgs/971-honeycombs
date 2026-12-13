import FrontierFlagTests
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace C020
def lang : Language := ⟨66,by decide,⟨0x600180000c0030000180060000004001010204082040000202041000404082000010004040810208002000c183000c00000000030600000,0x20c07ef9ebc76e9cb86ed9ab466c592e5ac17aa52b15a750992a446890a03e78e9c363c811244ca152c5cc19343868c16284880e182840608080,0x20b05e80fb75cb4d1978952182ec98c07eedd1e3a58a8e1a99b35284c23e7ab158c16e5c3466a94a3442848304a139c36488880e04021203c305,0x1f407b05fb976e1e3a68d99b76ac173258c552f50b53ab529532348851203c7ce1d3660b1a28649172054793223050e103430b0a243830804100,0x20bf80f5f3c74edc396ed5b3368c592f60b572b58a55275099225448d09f4074f1b3864d173054b13284490f203470b18245071014304040c001⟩,0x200000010⟩
def height (a : Fin lang.size) := Packed.digit 0x60b142c506101c2860e244060e2c50a1224408101c3870c284880e1828a12203860a102850c183060a142040618285081018304080840608080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x103020c0820608083040c1010608103000c080020408102081820604083040c10302001800608103040c0830208103040c103040c0820608180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer1 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p26 lang.T lang.mask := by decide +kernel
private theorem answer3 : ¬Occurs Tests.p34 lang.T lang.mask := by decide +kernel
private theorem answer4 : ¬Occurs Tests.p2 lang.T lang.mask := by decide +kernel
private theorem answer5 : Occurs Tests.p11 lang.T lang.mask := ⟨33,by decide +kernel⟩
private theorem answer6 : ¬Occurs Tests.p39 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=20 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n33).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n51).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n60).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n64).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n65).eval lang.T lang.mask := if_pos answer5
    _ = 20 := if_neg answer6
end C020
namespace C021
def lang : Language := ⟨66,by decide,⟨0x600180000c0030000180060000004001010204082040000202041000404082000010004040810208002000c183000c00000000030600000,0x20c07ef9ebc76e9cb86ed9ab466c592e5ac17aa52b15a750992a446890a03e78e9c363c811244ca152c5cc19343868c16284880e182840608080,0x20b05e80fb75cb4d1978952182ec98c07eedd1e3a58a8e1a99b35284c23e7ab158c16e5c3466a94a3442848304a139c36488880e04021203c305,0x1f407b05fb976e1e3a68d99b76ac173258c552f50b53ab529532348851203c7ce1d3660b1a28649172054793223050e103430b0a243830804100,0x20bf80f5f3c74edc396ed5b3368c592f60b572b58a55275099225448d09f4074f1b3864d173054b13284490f203470b18245071014304040c001⟩,0x1080000000000000⟩
def height (a : Fin lang.size) := Packed.digit 0x60b142c506101c2860e244060e2c50a1224408101c3870c284880e1828a12203860a102850c183060a142040618285081018304080840608080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x103020c0820608083040c1010608103000c080020408102081820604083040c10302001800608103040c0830208103040c103040c0820608180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer1 : Occurs Tests.p1 lang.T lang.mask := ⟨55,by decide +kernel⟩
private theorem answer2 : ¬Occurs Tests.p2 lang.T lang.mask := by decide +kernel
private theorem answer3 : Occurs Tests.p17 lang.T lang.mask := ⟨36,by decide +kernel⟩
private theorem answer4 : ¬Occurs Tests.p12 lang.T lang.mask := by decide +kernel
private theorem answer5 : ¬Occurs Tests.p11 lang.T lang.mask := by decide +kernel
private theorem answer6 : ¬Occurs Tests.p21 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=21 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n2).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n20).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n21).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n25).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n26).eval lang.T lang.mask := if_neg answer5
    _ = 21 := if_neg answer6
end C021
namespace C022
def lang : Language := ⟨66,by decide,⟨0x600180000c0030000180060000004001010204082040000202041000404082000010004040810208002000c183000c00000000030600000,0x20c07ef9ebc76e9cb86ed9ab466c592e5ac17aa52b15a750992a446890a03e78e9c363c811244ca152c5cc19343868c16284880e182840608080,0x20b05e80fb75cb4d1978952182ec98c07eedd1e3a58a8e1a99b35284c23e7ab158c16e5c3466a94a3442848304a139c36488880e04021203c305,0x1f407b05fb976e1e3a68d99b76ac173258c552f50b53ab529532348851203c7ce1d3660b1a28649172054793223050e103430b0a243830804100,0x20bf80f5f3c74edc396ed5b3368c592f60b572b58a55275099225448d09f4074f1b3864d173054b13284490f203470b18245071014304040c001⟩,0x1080000200000010⟩
def height (a : Fin lang.size) := Packed.digit 0x60b142c506101c2860e244060e2c50a1224408101c3870c284880e1828a12203860a102850c183060a142040618285081018304080840608080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x103020c0820608083040c1010608103000c080020408102081820604083040c10302001800608103040c0830208103040c103040c0820608180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer1 : Occurs Tests.p1 lang.T lang.mask := ⟨55,by decide +kernel⟩
private theorem answer2 : ¬Occurs Tests.p2 lang.T lang.mask := by decide +kernel
private theorem answer3 : Occurs Tests.p17 lang.T lang.mask := ⟨36,by decide +kernel⟩
private theorem answer4 : ¬Occurs Tests.p12 lang.T lang.mask := by decide +kernel
private theorem answer5 : Occurs Tests.p11 lang.T lang.mask := ⟨33,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=22 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n2).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n20).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n21).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n25).eval lang.T lang.mask := if_neg answer4
    _ = 22 := if_pos answer5
end C022
namespace C023
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda3556a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc030000⟩
def height (a : Fin lang.size) := Packed.digit 0x2444992203c892204478e204468c203c58c1c347901c3478e183468c182c50b163060b16285091a3060b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x6081810604082020c182040c182060808306081030608182020c1810204003000c102060418104081820608181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨85,by decide +kernel⟩
private theorem answer1 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer2 : Occurs Tests.p26 lang.T lang.mask := ⟨87,by decide +kernel⟩
private theorem answer3 : Occurs Tests.p27 lang.T lang.mask := ⟨38,by decide +kernel⟩
private theorem answer4 : Occurs Tests.p28 lang.T lang.mask := ⟨2,by decide +kernel⟩
private theorem answer5 : ¬Occurs Tests.p29 lang.T lang.mask := by decide +kernel
private theorem answer6 : Occurs Tests.p30 lang.T lang.mask := ⟨29,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=23 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n33).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n34).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n35).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n36).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n38).eval lang.T lang.mask := if_neg answer5
    _ = 23 := if_pos answer6
end C023
namespace C024
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda3556a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc000c0000⟩
def height (a : Fin lang.size) := Packed.digit 0x2444992203c892204478e204468c203c58c1c347901c3478e183468c182c50b163060b16285091a3060b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x6081810604082020c182040c182060808306081030608182020c1810204003000c102060418104081820608181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer1 : Occurs Tests.p1 lang.T lang.mask := ⟨19,by decide +kernel⟩
private theorem answer2 : ¬Occurs Tests.p2 lang.T lang.mask := by decide +kernel
private theorem answer3 : ¬Occurs Tests.p17 lang.T lang.mask := by decide +kernel
private theorem answer4 : Occurs Tests.p18 lang.T lang.mask := ⟨19,by decide +kernel⟩
private theorem answer5 : Occurs Tests.p22 lang.T lang.mask := ⟨29,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=24 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n2).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n20).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n27).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n28).eval lang.T lang.mask := if_pos answer4
    _ = 24 := if_pos answer5
end C024
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C020.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C021.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C022.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C023.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C024.identified
