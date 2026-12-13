import FrontierFlagTests
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace C050
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda35448d2254c9d42954ad0a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x2444890203c78e203c78e1c3468c182c58c142c78e1c3468c183458c182c50b163060b1628509122850b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x6081820604181020418206081820608083020c1020608182020c0830204003000c1020604181000c0030408181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨85,by decide +kernel⟩
private theorem answer1 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p26 lang.T lang.mask := by decide +kernel
private theorem answer3 : Occurs Tests.p34 lang.T lang.mask := ⟨61,by decide +kernel⟩
private theorem answer4 : ¬Occurs Tests.p31 lang.T lang.mask := by decide +kernel
private theorem answer5 : ¬Occurs Tests.p29 lang.T lang.mask := by decide +kernel
private theorem answer6 : ¬Occurs Tests.p30 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=50 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n33).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n51).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n52).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n57).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n59).eval lang.T lang.mask := if_neg answer5
    _ = 50 := if_neg answer6
end C050
namespace C051
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda35448d2254c9d42954ad0a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc03000000000000000⟩
def height (a : Fin lang.size) := Packed.digit 0x2444890203c78e203c78e1c3468c182c58c142c78e1c3468c183458c182c50b163060b1628509122850b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x6081820604181020418206081820608083020c1020608182020c0830204003000c1020604181000c0030408181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer1 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer2 : Occurs Tests.p26 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer3 : Occurs Tests.p27 lang.T lang.mask := ⟨48,by decide +kernel⟩
private theorem answer4 : ¬Occurs Tests.p28 lang.T lang.mask := by decide +kernel
private theorem answer5 : ¬Occurs Tests.p31 lang.T lang.mask := by decide +kernel
private theorem answer6 : ¬Occurs Tests.p30 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=51 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n33).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n34).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n35).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n39).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n42).eval lang.T lang.mask := if_neg answer5
    _ = 51 := if_neg answer6
end C051
namespace C052
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda35448d2254c9d42954ad0a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc0300000000300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x2444890203c78e203c78e1c3468c182c58c142c78e1c3468c183458c182c50b163060b1628509122850b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x6081820604181020418206081820608083020c1020608182020c0830204003000c1020604181000c0030408181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : Occurs Tests.p41 lang.T lang.mask := ⟨14,by decide +kernel⟩
private theorem answer2 : ¬Occurs Tests.p15 lang.T lang.mask := by decide +kernel
private theorem answer3 : ¬Occurs Tests.p31 lang.T lang.mask := by decide +kernel
private theorem answer4 : ¬Occurs Tests.p51 lang.T lang.mask := by decide +kernel
private theorem answer5 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer6 : ¬Occurs Tests.p55 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=52 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n68).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n84).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n92).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n95).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n97).eval lang.T lang.mask := if_neg answer5
    _ = 52 := if_neg answer6
end C052
namespace C053
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda35448d2254c9d42954ad0a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc0300000000c030000⟩
def height (a : Fin lang.size) := Packed.digit 0x2444890203c78e203c78e1c3468c182c58c142c78e1c3468c183458c182c50b163060b1628509122850b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x6081820604181020418206081820608083020c1020608182020c0830204003000c1020604181000c0030408181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : Occurs Tests.p41 lang.T lang.mask := ⟨16,by decide +kernel⟩
private theorem answer2 : ¬Occurs Tests.p15 lang.T lang.mask := by decide +kernel
private theorem answer3 : ¬Occurs Tests.p31 lang.T lang.mask := by decide +kernel
private theorem answer4 : Occurs Tests.p51 lang.T lang.mask := ⟨32,by decide +kernel⟩
private theorem answer5 : Occurs Tests.p53 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer6 : Occurs Tests.p55 lang.T lang.mask := ⟨29,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=53 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n68).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n84).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n92).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n93).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n94).eval lang.T lang.mask := if_pos answer5
    _ = 53 := if_pos answer6
end C053
namespace C054
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda35448d2254c9d42954ad0a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc0300000000f03c000⟩
def height (a : Fin lang.size) := Packed.digit 0x2444890203c78e203c78e1c3468c182c58c142c78e1c3468c183458c182c50b163060b1628509122850b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x6081820604181020418206081820608083020c1020608182020c0830204003000c1020604181000c0030408181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : Occurs Tests.p41 lang.T lang.mask := ⟨14,by decide +kernel⟩
private theorem answer2 : Occurs Tests.p15 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer3 : ¬Occurs Tests.p42 lang.T lang.mask := by decide +kernel
private theorem answer4 : ¬Occurs Tests.p31 lang.T lang.mask := by decide +kernel
private theorem answer5 : Occurs Tests.p49 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer6 : Occurs Tests.p47 lang.T lang.mask := ⟨58,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=54 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n68).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n69).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n77).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n81).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n82).eval lang.T lang.mask := if_pos answer5
    _ = 54 := if_pos answer6
end C054
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C050.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C051.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C052.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C053.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C054.identified
