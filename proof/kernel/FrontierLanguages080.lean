import FrontierFlagTests
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace C080
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda3556a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284090a103860200182,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc00000c000f03c000⟩
def height (a : Fin lang.size) := Packed.digit 0x2444992203c890204478e204468c203c58c1c347901c3478e183468c182c50b163060b16285091a3060b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x608182060418002001820404182060808306081030608182020c1810204003000c102060418104081820608181060410206081820604181020418206081820608181060410206081820600180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨85,by decide +kernel⟩
private theorem answer1 : Occurs Tests.p1 lang.T lang.mask := ⟨42,by decide +kernel⟩
private theorem answer2 : Occurs Tests.p2 lang.T lang.mask := ⟨4,by decide +kernel⟩
private theorem answer3 : ¬Occurs Tests.p3 lang.T lang.mask := by decide +kernel
private theorem answer4 : Occurs Tests.p11 lang.T lang.mask := ⟨66,by decide +kernel⟩
private theorem answer5 : ¬Occurs Tests.p12 lang.T lang.mask := by decide +kernel
private theorem answer6 : ¬Occurs Tests.p8 lang.T lang.mask := by decide +kernel
private theorem answer7 : ¬Occurs Tests.p10 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=80 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n2).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n3).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n11).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n12).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n14).eval lang.T lang.mask := if_neg answer5
    _ = (Tests.n16).eval lang.T lang.mask := if_neg answer6
    _ = 80 := if_neg answer7
end C080
namespace C081
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda3556a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284090a103860200182,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc0300000000c030000⟩
def height (a : Fin lang.size) := Packed.digit 0x2444992203c890204478e204468c203c58c1c347901c3478e183468c182c50b163060b16285091a3060b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x608182060418002001820404182060808306081030608182020c1810204003000c102060418104081820608181060410206081820604181020418206081820608181060410206081820600180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : Occurs Tests.p29 lang.T lang.mask := ⟨14,by decide +kernel⟩
private theorem answer3 : ¬Occurs Tests.p56 lang.T lang.mask := by decide +kernel
private theorem answer4 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer5 : Occurs Tests.p59 lang.T lang.mask := ⟨41,by decide +kernel⟩
private theorem answer6 : Occurs Tests.p52 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer7 : Occurs Tests.p36 lang.T lang.mask := ⟨29,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=81 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n99).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n106).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n110).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n111).eval lang.T lang.mask := if_pos answer5
    _ = (Tests.n112).eval lang.T lang.mask := if_pos answer6
    _ = 81 := if_pos answer7
end C081
namespace C082
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda3556a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284090a103860200182,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc0300000000f03c000⟩
def height (a : Fin lang.size) := Packed.digit 0x2444992203c890204478e204468c203c58c1c347901c3478e183468c182c50b163060b16285091a3060b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x608182060418002001820404182060808306081030608182020c1810204003000c102060418104081820608181060410206081820604181020418206081820608181060410206081820600180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : Occurs Tests.p41 lang.T lang.mask := ⟨14,by decide +kernel⟩
private theorem answer2 : Occurs Tests.p15 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer3 : Occurs Tests.p42 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer4 : Occurs Tests.p37 lang.T lang.mask := ⟨31,by decide +kernel⟩
private theorem answer5 : Occurs Tests.p34 lang.T lang.mask := ⟨61,by decide +kernel⟩
private theorem answer6 : Occurs Tests.p43 lang.T lang.mask := ⟨29,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=82 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n68).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n69).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n70).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n71).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n72).eval lang.T lang.mask := if_pos answer5
    _ = 82 := if_pos answer6
end C082
namespace C083
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda3556a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284090a103860200182,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc03000000c0c0f0000⟩
def height (a : Fin lang.size) := Packed.digit 0x2444992203c890204478e204468c203c58c1c347901c3478e183468c182c50b163060b16285091a3060b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x608182060418002001820404182060808306081030608182020c1810204003000c102060418104081820608181060410206081820604181020418206081820608181060410206081820600180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : Occurs Tests.p29 lang.T lang.mask := ⟨14,by decide +kernel⟩
private theorem answer3 : ¬Occurs Tests.p56 lang.T lang.mask := by decide +kernel
private theorem answer4 : Occurs Tests.p1 lang.T lang.mask := ⟨19,by decide +kernel⟩
private theorem answer5 : Occurs Tests.p51 lang.T lang.mask := ⟨32,by decide +kernel⟩
private theorem answer6 : ¬Occurs Tests.p57 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=83 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n99).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n106).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n107).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n108).eval lang.T lang.mask := if_pos answer5
    _ = 83 := if_neg answer6
end C083
namespace C084
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda3556a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284090a103860200182,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c00000000f03c000⟩
def height (a : Fin lang.size) := Packed.digit 0x2444992203c890204478e204468c203c58c1c347901c3478e183468c182c50b163060b16285091a3060b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x608182060418002001820404182060808306081030608182020c1810204003000c102060418104081820608181060410206081820604181020418206081820608181060410206081820600180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : Occurs Tests.p41 lang.T lang.mask := ⟨14,by decide +kernel⟩
private theorem answer2 : Occurs Tests.p15 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer3 : Occurs Tests.p42 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer4 : ¬Occurs Tests.p37 lang.T lang.mask := by decide +kernel
private theorem answer5 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer6 : Occurs Tests.p46 lang.T lang.mask := ⟨29,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=84 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n68).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n69).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n70).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n74).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n76).eval lang.T lang.mask := if_neg answer5
    _ = 84 := if_pos answer6
end C084
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C080.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C081.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C082.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C083.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C084.identified
