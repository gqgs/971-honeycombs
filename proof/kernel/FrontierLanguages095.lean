import FrontierFlagTests
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace C095
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e5ca9b323c693221c28b120417af1fbe72e1dba6cdd5aa52a13a64a911a26ad19b262c17ae5ab10a03e78e9c3668c982e58a9426488901e3868c16284090a103860200182,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x2c54a94284c99224449922444890203c78e1c34890203c78e1c3468c182c70d1a3060b16285091a3060b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x608182060418102041820608181060408102041020608182060418102041020608182060418104081820608181060410206081820604181020418206081820608181060410206081820600180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨85,by decide +kernel⟩
private theorem answer1 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p26 lang.T lang.mask := by decide +kernel
private theorem answer3 : ¬Occurs Tests.p34 lang.T lang.mask := by decide +kernel
private theorem answer4 : Occurs Tests.p2 lang.T lang.mask := ⟨6,by decide +kernel⟩
private theorem answer5 : ¬Occurs Tests.p38 lang.T lang.mask := by decide +kernel
private theorem answer6 : ¬Occurs Tests.p35 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=95 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n33).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n51).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n60).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n61).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n63).eval lang.T lang.mask := if_neg answer5
    _ = 95 := if_neg answer6
end C095
namespace C096
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0x40c0010c1c20512226cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c162a7cea54e851ad5ea55,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x40c08208141840c1428608143880c1c48a10243861024388142c48a182c50b163060b1628509122850b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x20c003040c1030408083020c103040c103040c081020c083040c1030408083020c1020604181020c0830408181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p29 lang.T lang.mask := by decide +kernel
private theorem answer3 : Occurs Tests.p31 lang.T lang.mask := ⟨56,by decide +kernel⟩
private theorem answer4 : Occurs Tests.p58 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer5 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer6 : Occurs Tests.p59 lang.T lang.mask := ⟨34,by decide +kernel⟩
private theorem answer7 : Occurs Tests.p30 lang.T lang.mask := ⟨31,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=96 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n115).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n116).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n117).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n118).eval lang.T lang.mask := if_neg answer5
    _ = (Tests.n119).eval lang.T lang.mask := if_pos answer6
    _ = 96 := if_pos answer7
end C096
namespace C097
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0x40c0010c1c20512226cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda3556a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c162a7cea54e851ad5ea55,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x40c08208141840c1428608143880c1c48a10243861024388142c48a182c50b163060b1628509122850b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x20c003040c1030408083020c103040c103040c081020c083040c1030408083020c1020604181020c0830408181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p29 lang.T lang.mask := by decide +kernel
private theorem answer3 : Occurs Tests.p31 lang.T lang.mask := ⟨56,by decide +kernel⟩
private theorem answer4 : Occurs Tests.p58 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer5 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer6 : Occurs Tests.p59 lang.T lang.mask := ⟨34,by decide +kernel⟩
private theorem answer7 : ¬Occurs Tests.p30 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=97 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n115).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n116).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n117).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n118).eval lang.T lang.mask := if_neg answer5
    _ = (Tests.n119).eval lang.T lang.mask := if_pos answer6
    _ = 97 := if_neg answer7
end C097
namespace C098
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0x40c0010c1c20512226cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda3556a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c162a7cea54e851ad5ea55,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc030000⟩
def height (a : Fin lang.size) := Packed.digit 0x40c08208141840c1428608143880c1c48a10243861024388142c48a182c50b163060b1628509122850b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x20c003040c1030408083020c103040c103040c081020c083040c1030408083020c1020604181020c0830408181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p29 lang.T lang.mask := by decide +kernel
private theorem answer3 : ¬Occurs Tests.p31 lang.T lang.mask := by decide +kernel
private theorem answer4 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer5 : Occurs Tests.p58 lang.T lang.mask := ⟨31,by decide +kernel⟩
private theorem answer6 : Occurs Tests.p16 lang.T lang.mask := ⟨17,by decide +kernel⟩
private theorem answer7 : Occurs Tests.p30 lang.T lang.mask := ⟨29,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=98 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n115).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n123).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n127).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n128).eval lang.T lang.mask := if_pos answer5
    _ = (Tests.n129).eval lang.T lang.mask := if_pos answer6
    _ = 98 := if_pos answer7
end C098
namespace C099
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0x40c0010c1c20512226cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda3556a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c162a7cea54e851ad5ea55,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xf03c000⟩
def height (a : Fin lang.size) := Packed.digit 0x40c08208141840c1428608143880c1c48a10243861024388142c48a182c50b163060b1628509122850b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x20c003040c1030408083020c103040c103040c081020c083040c1030408083020c1020604181020c0830408181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : Occurs Tests.p29 lang.T lang.mask := ⟨15,by decide +kernel⟩
private theorem answer3 : Occurs Tests.p56 lang.T lang.mask := ⟨78,by decide +kernel⟩
private theorem answer4 : Occurs Tests.p34 lang.T lang.mask := ⟨63,by decide +kernel⟩
private theorem answer5 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer6 : ¬Occurs Tests.p36 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=99 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n99).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n100).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n101).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n103).eval lang.T lang.mask := if_neg answer5
    _ = 99 := if_neg answer6
end C099
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C095.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C096.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C097.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C098.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C099.identified
