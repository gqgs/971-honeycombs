import FrontierFlagTests
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace C000
def lang : Language := ⟨22,by decide,⟨0x6001800008081040010102080030600000,0xa9426488901e3868c16284880e182840608080,0xa8f1c28490284c407084888d180c10b0c14080,0x914225498f203470b18284090c1c2830804100,0xa9328449101c3c60d16245071014304040c001⟩,0x0⟩
def height (a : Fin lang.size) := Packed.digit 0x50a122440a12203860a203860a101840608080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x103020c0820608181020c103040c0820608180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer1 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p26 lang.T lang.mask := by decide +kernel
private theorem answer3 : ¬Occurs Tests.p34 lang.T lang.mask := by decide +kernel
private theorem answer4 : ¬Occurs Tests.p2 lang.T lang.mask := by decide +kernel
private theorem answer5 : ¬Occurs Tests.p11 lang.T lang.mask := by decide +kernel
private theorem answer6 : Occurs Tests.p40 lang.T lang.mask := ⟨7,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=0 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n33).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n51).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n60).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n64).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n66).eval lang.T lang.mask := if_neg answer5
    _ = 0 := if_pos answer6
end C000
namespace C001
def lang : Language := ⟨44,by decide,⟨0x3060010102080020204100000c003000000006001800008081040010102080030600000,0x56a94a84e992a446890a03e78e9c36449132854b173064d101e3868c16284880e182840608080,0x56a932540a541f3c68ca7488cc17208909d3858a8f1c2849b284c407084888d180c10b0c14080,0x56a55275099225448d09f4074f1b3860b1a2864917225498f203470b18284090c1c2830804100,0x54ad4294e9532348851203c7ce1d3664d173054b1328449101c3c60d16245071014304040c001⟩,0x3180⟩
def height (a : Fin lang.size) := Packed.digit 0x224078e1e3868c162858e1a3058c162450a162c50a122440a12203860a203860a101840608080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x608181020c1030404182060808302001800608103020c0820608181020c103040c0820608180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨43,by decide +kernel⟩
private theorem answer1 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer2 : Occurs Tests.p26 lang.T lang.mask := ⟨43,by decide +kernel⟩
private theorem answer3 : ¬Occurs Tests.p27 lang.T lang.mask := by decide +kernel
private theorem answer4 : Occurs Tests.p33 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer5 : Occurs Tests.p34 lang.T lang.mask := ⟨31,by decide +kernel⟩
private theorem answer6 : ¬Occurs Tests.p16 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=1 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n33).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n34).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n43).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n44).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n45).eval lang.T lang.mask := if_pos answer5
    _ = 1 := if_neg answer6
end C001
namespace C002
def lang : Language := ⟨44,by decide,⟨0x3060010102080020204100000c003000000006001800008081040010102080030600000,0x410308992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182a750a552b,0x56a932540a541f3c68ca7488cc17208909d3858a8f1c2849b284c407084888d180c10b0c14080,0x56a55275099225448d09f4074f1b3860b1a2864917225498f203470b18284090c1c2830804100,0x54ad4294e9532348851203c7ce1d3664d173054b1328449101c3c60d16245071014304040c001⟩,0x3180⟩
def height (a : Fin lang.size) := Packed.digit 0x2081840a102860e204860e2048a162450a162c50a122440a12203860a203860a101840608080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0xc10304041820608181020c10304041810608103020c0820608181020c103040c0820608180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : Occurs Tests.p29 lang.T lang.mask := ⟨8,by decide +kernel⟩
private theorem answer3 : Occurs Tests.p56 lang.T lang.mask := ⟨39,by decide +kernel⟩
private theorem answer4 : ¬Occurs Tests.p34 lang.T lang.mask := by decide +kernel
private theorem answer5 : ¬Occurs Tests.p16 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=2 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n99).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n100).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n104).eval lang.T lang.mask := if_neg answer4
    _ = 2 := if_neg answer5
end C002
namespace C003
def lang : Language := ⟨44,by decide,⟨0x3060010102080020204100000c003000000006001800008081040010102080030600000,0x410308992a446890a03e78e9c36449132854b173064d101e3868c16284880e182a750a552b,0x56a932540a541f3c68ca7488cc17208909d3858a8f1c2849b284c407084888d180c10b0c14080,0x56a55275099225448d09f4074f1b3860b1a2864917225498f203470b18284090c1c2830804100,0x54ad4294e9532348851203c7ce1d3664d173054b1328449101c3c60d16245071014304040c001⟩,0x3180⟩
def height (a : Fin lang.size) := Packed.digit 0x2081840a102860e204860e2048a162450a162c50a122440a12203860a203860a101840608080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0xc10304041820608181020c10304041810608103020c0820608181020c103040c0820608180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : ¬Occurs Tests.p41 lang.T lang.mask := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p29 lang.T lang.mask := by decide +kernel
private theorem answer3 : ¬Occurs Tests.p31 lang.T lang.mask := by decide +kernel
private theorem answer4 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer5 : Occurs Tests.p58 lang.T lang.mask := ⟨15,by decide +kernel⟩
private theorem answer6 : ¬Occurs Tests.p16 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=3 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n98).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n115).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n123).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n127).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n128).eval lang.T lang.mask := if_pos answer5
    _ = 3 := if_neg answer6
end C003
namespace C004
def lang : Language := ⟨44,by decide,⟨0x1800600003000c00000080020204081040800200080810204100040018306001800000000,0x4c9522344ad529509d0a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0x4c7cf1528ace9c26490a054a52a4224078e12214274688d9a32603860a10b961a3058a0200182,0x50a93ab528d2a24c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0x56a55275099225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩,0x300c000⟩
def height (a : Fin lang.size) := Packed.digit 0x162c50a1228509122058a1424488101c3860c14488101c3860c14284080c284080c1820404080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x40c0830208181060410206081820604181020418206081820608181060410206081820604180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : ¬Occurs Tests.p0 lang.T lang.mask := by decide +kernel
private theorem answer1 : Occurs Tests.p41 lang.T lang.mask := ⟨14,by decide +kernel⟩
private theorem answer2 : ¬Occurs Tests.p15 lang.T lang.mask := by decide +kernel
private theorem answer3 : Occurs Tests.p31 lang.T lang.mask := ⟨29,by decide +kernel⟩
private theorem answer4 : ¬Occurs Tests.p51 lang.T lang.mask := by decide +kernel
private theorem answer5 : ¬Occurs Tests.p47 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=4 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n67).eval lang.T lang.mask := if_neg answer0
    _ = (Tests.n68).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n84).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n85).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n90).eval lang.T lang.mask := if_neg answer4
    _ = 4 := if_neg answer5
end C004
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C000.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C001.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C002.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C003.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C004.identified
