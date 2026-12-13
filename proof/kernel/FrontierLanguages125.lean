import FrontierFlagTests
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace C125
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0x4103081430710266cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda3556a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c162a74fa146953a956b57,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000000c0c0f0000⟩
def height (a : Fin lang.size) := Packed.digit 0x20810306102050a182050a183070e2040912283070e20409122850b162c48a142c58b1628509142c58b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0xc083040c1030408083020c103040c103040c081020c083040c1030404083020c1020604181020c0820608181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : Occurs Tests.p29 lang.T lang.mask := ⟨14,by decide +kernel⟩
private theorem answer3 : ¬Occurs Tests.p56 lang.T lang.mask := by decide +kernel
private theorem answer4 : Occurs Tests.p1 lang.T lang.mask := ⟨19,by decide +kernel⟩
private theorem answer5 : ¬Occurs Tests.p51 lang.T lang.mask := by decide +kernel
private theorem answer6 : ¬Occurs Tests.p25 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=125 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n99).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n106).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n107).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n109).eval lang.T lang.mask := if_neg answer5
    _ = 125 := if_neg answer6
end C125
namespace C126
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0x4103081430710266cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda3556a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c162a74fa146953a956b57,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x30cc0000c000f03c000⟩
def height (a : Fin lang.size) := Packed.digit 0x20810306102050a182050a183070e2040912283070e20409122850b162c48a142c58b1628509142c58b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0xc083040c1030408083020c103040c103040c081020c083040c1030404083020c1020604181020c0820608181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : Occurs Tests.p41 lang.T lang.mask := ⟨14,by decide +kernel⟩
private theorem answer2 : Occurs Tests.p15 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer3 : Occurs Tests.p42 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer4 : ¬Occurs Tests.p37 lang.T lang.mask := by decide +kernel
private theorem answer5 : Occurs Tests.p1 lang.T lang.mask := ⟨42,by decide +kernel⟩
private theorem answer6 : ¬Occurs Tests.p45 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=126 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n68).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n69).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n70).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n74).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n75).eval lang.T lang.mask := if_pos answer5
    _ = 126 := if_neg answer6
end C126
namespace C127
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0x4103081430710266cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda35448d2254c9d42954ad0a03e78e9c3668c982e58a9426488901e3868c162a74fa146953a956b57,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x20810306102050a182050a183070e2040912283070e20409122850b162c48a142c58b1628509122850b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0xc083040c1030408083020c103040c103040c081020c083040c1030404083020c1020604181000c0030408181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p29 lang.T lang.mask := by decide +kernel
private theorem answer3 : ¬Occurs Tests.p31 lang.T lang.mask := by decide +kernel
private theorem answer4 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer5 : ¬Occurs Tests.p58 lang.T lang.mask := by decide +kernel
private theorem answer6 : ¬Occurs Tests.p30 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=127 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n115).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n123).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n127).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n130).eval lang.T lang.mask := if_neg answer5
    _ = 127 := if_neg answer6
end C127
namespace C128
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0x4103081430710266cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda35448d2254c9d42954ad0a03e78e9c3668c982e58a9426488901e3868c162a74fa146953a956b57,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0xc0300000000f03c000⟩
def height (a : Fin lang.size) := Packed.digit 0x20810306102050a182050a183070e2040912283070e20409122850b162c48a142c58b1628509122850b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0xc083040c1030408083020c103040c103040c081020c083040c1030404083020c1020604181000c0030408181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : Occurs Tests.p41 lang.T lang.mask := ⟨16,by decide +kernel⟩
private theorem answer2 : Occurs Tests.p15 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer3 : ¬Occurs Tests.p42 lang.T lang.mask := by decide +kernel
private theorem answer4 : ¬Occurs Tests.p31 lang.T lang.mask := by decide +kernel
private theorem answer5 : Occurs Tests.p49 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer6 : ¬Occurs Tests.p47 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=128 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n68).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n69).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n77).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n81).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n82).eval lang.T lang.mask := if_pos answer5
    _ = 128 := if_neg answer6
end C128
namespace C129
def lang : Language := ⟨88,by decide,⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0x4103081430710266cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed95aa52a13a64a911a26ad19b262c17ae5ab10a03e78e9c3668c982e58a9426488901e3868c162a74fa146953a956b57,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x20810306102050a182050a183070e2040912283070e20409122850b162c48a142c58b1628509142c58b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0xc083040c1030408083020c103040c103040c081020c083040c1030404083020c1020604181020c0820608181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : Occurs Tests.p29 lang.T lang.mask := ⟨17,by decide +kernel⟩
private theorem answer3 : Occurs Tests.p56 lang.T lang.mask := ⟨78,by decide +kernel⟩
private theorem answer4 : ¬Occurs Tests.p34 lang.T lang.mask := by decide +kernel
private theorem answer5 : Occurs Tests.p16 lang.T lang.mask := ⟨15,by decide +kernel⟩
private theorem answer6 : ¬Occurs Tests.p58 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=129 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n99).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n100).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n104).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n105).eval lang.T lang.mask := if_pos answer5
    _ = 129 := if_neg answer6
end C129
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C125.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C126.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C127.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C128.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C129.identified
