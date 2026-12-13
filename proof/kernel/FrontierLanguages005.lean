import FrontierFlagTests
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace C005
def lang : Language := ⟨44,by decide,⟨0x1800600003000c00000080020204081040800200080810204100040018306001800000000,0x56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284090a103860200182,0x4c7cf1528ace9c26490a054a52a4224078e12214274688d9a32603860a10b961a3058a0200182,0x50a93ab528d2a24c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0x56a55275099225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x162c50a1228509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x40c0830208181060410206081820604181020418206081820608181060410206081820600180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : Occurs Tests.p29 lang.T lang.mask := ⟨16,by decide +kernel⟩
private theorem answer3 : ¬Occurs Tests.p56 lang.T lang.mask := by decide +kernel
private theorem answer4 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer5 : Occurs Tests.p59 lang.T lang.mask := ⟨34,by decide +kernel⟩
private theorem answer6 : ¬Occurs Tests.p52 lang.T lang.mask := by decide +kernel
private theorem answer7 : ¬Occurs Tests.p51 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=5 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n99).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n106).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n110).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n111).eval lang.T lang.mask := if_pos answer5
    _ = (Tests.n113).eval lang.T lang.mask := if_neg answer6
    _ = 5 := if_neg answer7
end C005
namespace C006
def lang : Language := ⟨44,by decide,⟨0x1800600003000c00000080020204081040800200080810204100040018306001800000000,0x4c9522344ad529509d0a03e78e9c3668c982e58a9426488901e3868c16284090a103860200182,0x4c7cf1528ace9c26490a054a52a4224078e12214274688d9a32603860a10b961a3058a0200182,0x50a93ab528d2a24c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0x56a55275099225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x162c50a1228509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x40c0830208181060410206081820604181020418206081820608181060410206081820600180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : Occurs Tests.p29 lang.T lang.mask := ⟨16,by decide +kernel⟩
private theorem answer3 : ¬Occurs Tests.p56 lang.T lang.mask := by decide +kernel
private theorem answer4 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer5 : ¬Occurs Tests.p59 lang.T lang.mask := by decide +kernel
private theorem answer6 : ¬Occurs Tests.p51 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=6 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n99).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n106).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n110).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n114).eval lang.T lang.mask := if_neg answer5
    _ = 6 := if_neg answer6
end C006
namespace C007
def lang : Language := ⟨44,by decide,⟨0x6001800000003000c00000080020204081040800200080810204100040018306001800000000,0x448d2254c9d42954ad0a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0x2854f1f4c9ce9c264902150a52a4224078e122152b4688d9a32603860a10b961a3058a0200182,0x529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0x54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x122850b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x20c0830408181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : Occurs Tests.p41 lang.T lang.mask := ⟨14,by decide +kernel⟩
private theorem answer2 : ¬Occurs Tests.p15 lang.T lang.mask := by decide +kernel
private theorem answer3 : ¬Occurs Tests.p31 lang.T lang.mask := by decide +kernel
private theorem answer4 : Occurs Tests.p51 lang.T lang.mask := ⟨33,by decide +kernel⟩
private theorem answer5 : ¬Occurs Tests.p53 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=7 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n68).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n84).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n92).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n93).eval lang.T lang.mask := if_pos answer4
    _ = 7 := if_neg answer5
end C007
namespace C008
def lang : Language := ⟨44,by decide,⟨0x6001800000003000c00000080020204081040800200080810204100040018306001800000000,0x56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284090a103860200182,0x2854f1f4c9ce9c264902150a52a4224078e122152b4688d9a32603860a10b961a3058a0200182,0x529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0x54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x122850b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x20c0830408181060410206081820604181020418206081820608181060410206081820600180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : Occurs Tests.p29 lang.T lang.mask := ⟨16,by decide +kernel⟩
private theorem answer3 : ¬Occurs Tests.p56 lang.T lang.mask := by decide +kernel
private theorem answer4 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer5 : Occurs Tests.p59 lang.T lang.mask := ⟨34,by decide +kernel⟩
private theorem answer6 : ¬Occurs Tests.p52 lang.T lang.mask := by decide +kernel
private theorem answer7 : Occurs Tests.p51 lang.T lang.mask := ⟨33,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=8 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n99).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n106).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n110).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n111).eval lang.T lang.mask := if_pos answer5
    _ = (Tests.n113).eval lang.T lang.mask := if_neg answer6
    _ = 8 := if_pos answer7
end C008
namespace C009
def lang : Language := ⟨44,by decide,⟨0x6001800000003000c00000080020204081040800200080810204100040018306001800000000,0x448d2254c9d42954ad0a03e78e9c3668c982e58a9426488901e3868c16284090a103860200182,0x2854f1f4c9ce9c264902150a52a4224078e122152b4688d9a32603860a10b961a3058a0200182,0x529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0x54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x122850b1628509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x20c0830408181060410206081820604181020418206081820608181060410206081820600180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : Occurs Tests.p29 lang.T lang.mask := ⟨16,by decide +kernel⟩
private theorem answer3 : ¬Occurs Tests.p56 lang.T lang.mask := by decide +kernel
private theorem answer4 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer5 : ¬Occurs Tests.p59 lang.T lang.mask := by decide +kernel
private theorem answer6 : Occurs Tests.p51 lang.T lang.mask := ⟨33,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=9 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n99).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n106).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n110).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n114).eval lang.T lang.mask := if_neg answer5
    _ = 9 := if_pos answer6
end C009
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C005.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C006.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C007.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C008.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C009.identified
