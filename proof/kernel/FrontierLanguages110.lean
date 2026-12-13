import FrontierFlagTests
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace C110
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0x40c0010c1c20512226cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9123489532750a552b58b572f60c593368d50a03e78e9c3668c982e58a9426488901e3868c162a7cea54e851ad5ea55,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x40c08208141840c1428608143880c1c48a10243861024388142c48a182c48a142c58b1628509122850b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x20c003040c1030408083020c103040c103040c081020c083040c1030408003000c1020604181020c0830408181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p29 lang.T lang.mask := by decide +kernel
private theorem answer3 : Occurs Tests.p31 lang.T lang.mask := ⟨56,by decide +kernel⟩
private theorem answer4 : Occurs Tests.p58 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer5 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer6 : ¬Occurs Tests.p59 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=110 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n115).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n116).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n117).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n118).eval lang.T lang.mask := if_neg answer5
    _ = 110 := if_neg answer6
end C110
namespace C111
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0x40c0010c1c20512226cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9123489532750a552b58b572f60c593368d50a03e78e9c3668c982e58a9426488901e3868c162a7cea54e851ad5ea55,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc0300000000f03c000⟩
def height (a : Fin lang.size) := Packed.digit 0x40c08208141840c1428608143880c1c48a10243861024388142c48a182c48a142c58b1628509122850b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x20c003040c1030408083020c103040c103040c081020c083040c1030408003000c1020604181020c0830408181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : Occurs Tests.p41 lang.T lang.mask := ⟨14,by decide +kernel⟩
private theorem answer2 : Occurs Tests.p15 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer3 : ¬Occurs Tests.p42 lang.T lang.mask := by decide +kernel
private theorem answer4 : Occurs Tests.p31 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer5 : Occurs Tests.p44 lang.T lang.mask := ⟨56,by decide +kernel⟩
private theorem answer6 : ¬Occurs Tests.p47 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=111 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n68).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n69).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n77).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n78).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n79).eval lang.T lang.mask := if_pos answer5
    _ = 111 := if_neg answer6
end C111
namespace C112
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0x4103081430710266cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c162a74fa146953a956b57,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x20810306102050a182050a183070e2040912283070e20409122850b162c48a142c58b1628509142c58b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0xc083040c1030408083020c103040c103040c081020c083040c1030404083020c1020604181020c0820608181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p29 lang.T lang.mask := by decide +kernel
private theorem answer3 : Occurs Tests.p31 lang.T lang.mask := ⟨56,by decide +kernel⟩
private theorem answer4 : ¬Occurs Tests.p58 lang.T lang.mask := by decide +kernel
private theorem answer5 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer6 : Occurs Tests.p59 lang.T lang.mask := ⟨34,by decide +kernel⟩
private theorem answer7 : Occurs Tests.p30 lang.T lang.mask := ⟨31,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=112 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n115).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n116).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n120).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n121).eval lang.T lang.mask := if_neg answer5
    _ = (Tests.n122).eval lang.T lang.mask := if_pos answer6
    _ = 112 := if_pos answer7
end C112
namespace C113
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0x4103081430710266cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda3556a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c162a74fa146953a956b57,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x20810306102050a182050a183070e2040912283070e20409122850b162c48a142c58b1628509142c58b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0xc083040c1030408083020c103040c103040c081020c083040c1030404083020c1020604181020c0820608181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p29 lang.T lang.mask := by decide +kernel
private theorem answer3 : Occurs Tests.p31 lang.T lang.mask := ⟨56,by decide +kernel⟩
private theorem answer4 : ¬Occurs Tests.p58 lang.T lang.mask := by decide +kernel
private theorem answer5 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer6 : Occurs Tests.p59 lang.T lang.mask := ⟨34,by decide +kernel⟩
private theorem answer7 : ¬Occurs Tests.p30 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=113 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n115).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n116).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n120).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n121).eval lang.T lang.mask := if_neg answer5
    _ = (Tests.n122).eval lang.T lang.mask := if_pos answer6
    _ = 113 := if_neg answer7
end C113
namespace C114
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0x4103081430710266cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda3556a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c162a74fa146953a956b57,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc030000⟩
def height (a : Fin lang.size) := Packed.digit 0x20810306102050a182050a183070e2040912283070e20409122850b162c48a142c58b1628509142c58b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0xc083040c1030408083020c103040c103040c081020c083040c1030404083020c1020604181020c0820608181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p29 lang.T lang.mask := by decide +kernel
private theorem answer3 : ¬Occurs Tests.p31 lang.T lang.mask := by decide +kernel
private theorem answer4 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer5 : ¬Occurs Tests.p58 lang.T lang.mask := by decide +kernel
private theorem answer6 : Occurs Tests.p30 lang.T lang.mask := ⟨29,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=114 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n115).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n123).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n127).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n130).eval lang.T lang.mask := if_neg answer5
    _ = 114 := if_pos answer6
end C114
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C110.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C111.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C112.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C113.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C114.identified
