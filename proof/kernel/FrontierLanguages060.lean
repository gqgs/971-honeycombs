import FrontierFlagTests
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace C060
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9123489532750a552b58b572f60c593368d50a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x22409111e3880f1e4070d1e3860b1a3050b163070f1a3070d163060c182c48a142c58b1628509142c58b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x6081820604181020418206081820608083020c1020608182020c0810204003000c1020604181000c0020608181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨85,by decide +kernel⟩
private theorem answer1 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p26 lang.T lang.mask := by decide +kernel
private theorem answer3 : Occurs Tests.p34 lang.T lang.mask := ⟨63,by decide +kernel⟩
private theorem answer4 : Occurs Tests.p31 lang.T lang.mask := ⟨56,by decide +kernel⟩
private theorem answer5 : Occurs Tests.p37 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer6 : ¬Occurs Tests.p29 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=60 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n33).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n51).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n52).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n53).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n54).eval lang.T lang.mask := if_pos answer5
    _ = 60 := if_neg answer6
end C060
namespace C061
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9123489532750a552b58b572f60c593368d50a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc03000000000000000⟩
def height (a : Fin lang.size) := Packed.digit 0x22409111e3880f1e4070d1e3860b1a3050b163070f1a3070d163060c182c48a142c58b1628509142c58b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x6081820604181020418206081820608083020c1020608182020c0810204003000c1020604181000c0020608181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer1 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer2 : Occurs Tests.p26 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer3 : ¬Occurs Tests.p27 lang.T lang.mask := by decide +kernel
private theorem answer4 : Occurs Tests.p33 lang.T lang.mask := ⟨36,by decide +kernel⟩
private theorem answer5 : Occurs Tests.p34 lang.T lang.mask := ⟨26,by decide +kernel⟩
private theorem answer6 : Occurs Tests.p16 lang.T lang.mask := ⟨70,by decide +kernel⟩
private theorem answer7 : Occurs Tests.p29 lang.T lang.mask := ⟨73,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=61 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n33).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n34).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n43).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n44).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n45).eval lang.T lang.mask := if_pos answer5
    _ = (Tests.n46).eval lang.T lang.mask := if_pos answer6
    _ = 61 := if_pos answer7
end C061
namespace C062
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9123489532750a552b58b572f60c593368d50a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc0300000000300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x22409111e3880f1e4070d1e3860b1a3050b163070f1a3070d163060c182c48a142c58b1628509142c58b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x6081820604181020418206081820608083020c1020608182020c0810204003000c1020604181000c0020608181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : Occurs Tests.p41 lang.T lang.mask := ⟨14,by decide +kernel⟩
private theorem answer2 : ¬Occurs Tests.p15 lang.T lang.mask := by decide +kernel
private theorem answer3 : Occurs Tests.p31 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer4 : ¬Occurs Tests.p51 lang.T lang.mask := by decide +kernel
private theorem answer5 : Occurs Tests.p47 lang.T lang.mask := ⟨58,by decide +kernel⟩
private theorem answer6 : ¬Occurs Tests.p54 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=62 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n68).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n84).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n85).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n90).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n91).eval lang.T lang.mask := if_pos answer5
    _ = 62 := if_neg answer6
end C062
namespace C063
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9123489532750a552b58b572f60c593368d50a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc0300000000c030000⟩
def height (a : Fin lang.size) := Packed.digit 0x22409111e3880f1e4070d1e3860b1a3050b163070f1a3070d163060c182c48a142c58b1628509142c58b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x6081820604181020418206081820608083020c1020608182020c0810204003000c1020604181000c0020608181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : Occurs Tests.p41 lang.T lang.mask := ⟨16,by decide +kernel⟩
private theorem answer2 : ¬Occurs Tests.p15 lang.T lang.mask := by decide +kernel
private theorem answer3 : Occurs Tests.p31 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer4 : Occurs Tests.p51 lang.T lang.mask := ⟨32,by decide +kernel⟩
private theorem answer5 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer6 : ¬Occurs Tests.p52 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=63 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n68).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n84).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n85).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n86).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n88).eval lang.T lang.mask := if_neg answer5
    _ = 63 := if_neg answer6
end C063
namespace C064
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9123489532750a552b58b572f60c593368d50a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc0300000000f03c000⟩
def height (a : Fin lang.size) := Packed.digit 0x22409111e3880f1e4070d1e3860b1a3050b163070f1a3070d163060c182c48a142c58b1628509142c58b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x6081820604181020418206081820608083020c1020608182020c0810204003000c1020604181000c0020608181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : Occurs Tests.p41 lang.T lang.mask := ⟨14,by decide +kernel⟩
private theorem answer2 : Occurs Tests.p15 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer3 : ¬Occurs Tests.p42 lang.T lang.mask := by decide +kernel
private theorem answer4 : Occurs Tests.p31 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer5 : ¬Occurs Tests.p44 lang.T lang.mask := by decide +kernel
private theorem answer6 : Occurs Tests.p48 lang.T lang.mask := ⟨19,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=64 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n68).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n69).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n77).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n78).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n80).eval lang.T lang.mask := if_neg answer5
    _ = 64 := if_pos answer6
end C064
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C060.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C061.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C062.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C063.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C064.identified
