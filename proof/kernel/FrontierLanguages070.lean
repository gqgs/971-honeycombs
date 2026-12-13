import FrontierFlagTests
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace C070
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890213a70f9e3260d9a2c5c9922a5078e224058a1a304880e182840608080,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc03000000000000000⟩
def height (a : Fin lang.size) := Packed.digit 0x2c54a94284c99224449922444890203c78e1c34890203c78e1c3468c182c70d1a3060b16285091a3060b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x608182060418102041820608181060408102041020608182060418102041020608182060418104081820608181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer1 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer2 : Occurs Tests.p26 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer3 : Occurs Tests.p27 lang.T lang.mask := ⟨48,by decide +kernel⟩
private theorem answer4 : ¬Occurs Tests.p28 lang.T lang.mask := by decide +kernel
private theorem answer5 : Occurs Tests.p31 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer6 : Occurs Tests.p30 lang.T lang.mask := ⟨58,by decide +kernel⟩
private theorem answer7 : ¬Occurs Tests.p32 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=70 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n33).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n34).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n35).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n39).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n40).eval lang.T lang.mask := if_pos answer5
    _ = (Tests.n41).eval lang.T lang.mask := if_pos answer6
    _ = 70 := if_neg answer7
end C070
namespace C071
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890213a70f9e3260d9a2c5c9922a5078e224058a1a304880e182840608080,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc03c0c000000000000⟩
def height (a : Fin lang.size) := Packed.digit 0x2c54a94284c99224449922444890203c78e1c34890203c78e1c3468c182c70d1a3060b16285091a3060b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x608182060418102041820608181060408102041020608182060418102041020608182060418104081820608181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer1 : Occurs Tests.p1 lang.T lang.mask := ⟨50,by decide +kernel⟩
private theorem answer2 : Occurs Tests.p2 lang.T lang.mask := ⟨32,by decide +kernel⟩
private theorem answer3 : ¬Occurs Tests.p3 lang.T lang.mask := by decide +kernel
private theorem answer4 : Occurs Tests.p11 lang.T lang.mask := ⟨58,by decide +kernel⟩
private theorem answer5 : Occurs Tests.p12 lang.T lang.mask := ⟨58,by decide +kernel⟩
private theorem answer6 : Occurs Tests.p13 lang.T lang.mask := ⟨29,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=71 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n2).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n3).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n11).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n12).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n13).eval lang.T lang.mask := if_pos answer5
    _ = 71 := if_pos answer6
end C071
namespace C072
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284090a103860200182,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x2c54a94284c99224449922444890203c78e1c34890203c78e1c3468c182c70d1a3060b16285091a3060b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x608182060418102041820608181060408102041020608182060418102041020608182060418104081820608181060410206081820604181020418206081820608181060410206081820600180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨85,by decide +kernel⟩
private theorem answer1 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p26 lang.T lang.mask := by decide +kernel
private theorem answer3 : Occurs Tests.p34 lang.T lang.mask := ⟨24,by decide +kernel⟩
private theorem answer4 : Occurs Tests.p31 lang.T lang.mask := ⟨56,by decide +kernel⟩
private theorem answer5 : ¬Occurs Tests.p37 lang.T lang.mask := by decide +kernel
private theorem answer6 : Occurs Tests.p35 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer7 : Occurs Tests.p30 lang.T lang.mask := ⟨31,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=72 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n33).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n51).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n52).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n53).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n55).eval lang.T lang.mask := if_neg answer5
    _ = (Tests.n56).eval lang.T lang.mask := if_pos answer6
    _ = 72 := if_pos answer7
end C072
namespace C073
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda3556a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284090a103860200182,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x2444992203c890204478e204468c203c58c1c347901c3478e183468c182c50b163060b16285091a3060b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x608182060418002001820404182060808306081030608182020c1810204003000c102060418104081820608181060410206081820604181020418206081820608181060410206081820600180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨85,by decide +kernel⟩
private theorem answer1 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p26 lang.T lang.mask := by decide +kernel
private theorem answer3 : Occurs Tests.p34 lang.T lang.mask := ⟨24,by decide +kernel⟩
private theorem answer4 : Occurs Tests.p31 lang.T lang.mask := ⟨56,by decide +kernel⟩
private theorem answer5 : ¬Occurs Tests.p37 lang.T lang.mask := by decide +kernel
private theorem answer6 : Occurs Tests.p35 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer7 : ¬Occurs Tests.p30 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=73 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n33).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n51).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n52).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n53).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n55).eval lang.T lang.mask := if_neg answer5
    _ = (Tests.n56).eval lang.T lang.mask := if_pos answer6
    _ = 73 := if_neg answer7
end C073
namespace C074
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda3556a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284090a103860200182,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc030000⟩
def height (a : Fin lang.size) := Packed.digit 0x2444992203c890204478e204468c203c58c1c347901c3478e183468c182c50b163060b16285091a3060b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x608182060418002001820404182060808306081030608182020c1810204003000c102060418104081820608181060410206081820604181020418206081820608181060410206081820600180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨85,by decide +kernel⟩
private theorem answer1 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p26 lang.T lang.mask := by decide +kernel
private theorem answer3 : Occurs Tests.p34 lang.T lang.mask := ⟨63,by decide +kernel⟩
private theorem answer4 : ¬Occurs Tests.p31 lang.T lang.mask := by decide +kernel
private theorem answer5 : Occurs Tests.p29 lang.T lang.mask := ⟨14,by decide +kernel⟩
private theorem answer6 : Occurs Tests.p30 lang.T lang.mask := ⟨29,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=74 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n33).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n51).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n52).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n57).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n58).eval lang.T lang.mask := if_pos answer5
    _ = 74 := if_pos answer6
end C074
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C070.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C071.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C072.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C073.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C074.identified
