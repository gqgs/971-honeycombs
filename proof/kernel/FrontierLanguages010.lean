import FrontierFlagTests
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace C010
def lang : Language := ⟨66,by decide,⟨0x600180000c0030000180060000004001010204082040000202041000404082000010004040810208002000c183000c00000000030600000,0x20c07ef9eb76cd5a3378edd3970c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0x20b05e80fb75cb4d1978952182ec98c07eedd1e3a58a8e1a99b35284c23e7ab158c16e5c3466a94a3442848304a139c36488880e04021203c305,0x1f407b05fb976e1e3a68d99b76ac173258c552f50b53ab529532348851203c7ce1d3660b1a28649172054793223050e103430b0a243830804100,0x20bf80f5f3c74edc396ed5b3368c592f60b572b58a55275099225448d09f4074f1b3864d173054b13284490f203470b18245071014304040c001⟩,0xc00180000⟩
def height (a : Fin lang.size) := Packed.digit 0x60c162c50b16285091428489103058b142848910203870c284880e1828a12203860a244080e1c3060a142040618285081018304080840608080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x103020c0820604181040c0830208103040c103020c08102081820604083040c103020c103040c103040c0830208103040c103040c0820608180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨7,by decide +kernel⟩
private theorem answer1 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer2 : Occurs Tests.p26 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer3 : Occurs Tests.p27 lang.T lang.mask := ⟨65,by decide +kernel⟩
private theorem answer4 : Occurs Tests.p28 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer5 : Occurs Tests.p29 lang.T lang.mask := ⟨22,by decide +kernel⟩
private theorem answer6 : ¬Occurs Tests.p16 lang.T lang.mask := by decide +kernel
theorem identified : Tests.tree.eval lang.T lang.mask=10 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n33).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n34).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n35).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n36).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n37).eval lang.T lang.mask := if_pos answer5
    _ = 10 := if_neg answer6
end C010
namespace C011
def lang : Language := ⟨66,by decide,⟨0x600180000c0030000180060000004001010204082040000202041000404082000010004040810208002000c183000c00000000030600000,0x20c07ef9eb76cd5a3378edd3970c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0x20b05e80fb75cb4d1978952182ec98c07eedd1e3a58a8e1a99b35284c23e7ab158c16e5c3466a94a3442848304a139c36488880e04021203c305,0x1f407b05fb976e1e3a68d99b76ac173258c552f50b53ab529532348851203c7ce1d3660b1a28649172054793223050e103430b0a243830804100,0x20bf80f5f3c74edc396ed5b3368c592f60b572b58a55275099225448d09f4074f1b3864d173054b13284490f203470b18245071014304040c001⟩,0x60000600000⟩
def height (a : Fin lang.size) := Packed.digit 0x60c162c50b16285091428489103058b142848910203870c284880e1828a12203860a244080e1c3060a142040618285081018304080840608080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x103020c0820604181040c0830208103040c103020c08102081820604083040c103020c103040c103040c0830208103040c103040c0820608180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨7,by decide +kernel⟩
private theorem answer1 : ¬Occurs Tests.p1 lang.T lang.mask := by decide +kernel
private theorem answer2 : Occurs Tests.p26 lang.T lang.mask := ⟨5,by decide +kernel⟩
private theorem answer3 : Occurs Tests.p27 lang.T lang.mask := ⟨65,by decide +kernel⟩
private theorem answer4 : Occurs Tests.p28 lang.T lang.mask := ⟨5,by decide +kernel⟩
private theorem answer5 : Occurs Tests.p29 lang.T lang.mask := ⟨20,by decide +kernel⟩
private theorem answer6 : Occurs Tests.p16 lang.T lang.mask := ⟨22,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=11 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n33).eval lang.T lang.mask := if_neg answer1
    _ = (Tests.n34).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n35).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n36).eval lang.T lang.mask := if_pos answer4
    _ = (Tests.n37).eval lang.T lang.mask := if_pos answer5
    _ = 11 := if_pos answer6
end C011
namespace C012
def lang : Language := ⟨66,by decide,⟨0x600180000c0030000180060000004001010204082040000202041000404082000010004040810208002000c183000c00000000030600000,0x20c07ef9eb76cd5a3378edd3970c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0x20b05e80fb75cb4d1978952182ec98c07eedd1e3a58a8e1a99b35284c23e7ab158c16e5c3466a94a3442848304a139c36488880e04021203c305,0x1f407b05fb976e1e3a68d99b76ac173258c552f50b53ab529532348851203c7ce1d3660b1a28649172054793223050e103430b0a243830804100,0x20bf80f5f3c74edc396ed5b3368c592f60b572b58a55275099225448d09f4074f1b3864d173054b13284490f203470b18245071014304040c001⟩,0x4000000000⟩
def height (a : Fin lang.size) := Packed.digit 0x60c162c50b16285091428489103058b142848910203870c284880e1828a12203860a244080e1c3060a142040618285081018304080840608080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x103020c0820604181040c0830208103040c103020c08102081820604083040c103020c103040c103040c0830208103040c103040c0820608180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer1 : Occurs Tests.p1 lang.T lang.mask := ⟨38,by decide +kernel⟩
private theorem answer2 : ¬Occurs Tests.p2 lang.T lang.mask := by decide +kernel
private theorem answer3 : Occurs Tests.p17 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer4 : ¬Occurs Tests.p12 lang.T lang.mask := by decide +kernel
private theorem answer5 : ¬Occurs Tests.p11 lang.T lang.mask := by decide +kernel
private theorem answer6 : Occurs Tests.p21 lang.T lang.mask := ⟨0,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=12 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n2).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n20).eval lang.T lang.mask := if_neg answer2
    _ = (Tests.n21).eval lang.T lang.mask := if_pos answer3
    _ = (Tests.n25).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n26).eval lang.T lang.mask := if_neg answer5
    _ = 12 := if_pos answer6
end C012
namespace C013
def lang : Language := ⟨66,by decide,⟨0x600180000c0030000180060000004001010204082040000202041000404082000010004040810208002000c183000c00000000030600000,0x20c07ef9eb76cd5a3378edd3970c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0x20b05e80fb75cb4d1978952182ec98c07eedd1e3a58a8e1a99b35284c23e7ab158c16e5c3466a94a3442848304a139c36488880e04021203c305,0x1f407b05fb976e1e3a68d99b76ac173258c552f50b53ab529532348851203c7ce1d3660b1a28649172054793223050e103430b0a243830804100,0x20bf80f5f3c74edc396ed5b3368c592f60b572b58a55275099225448d09f4074f1b3864d173054b13284490f203470b18245071014304040c001⟩,0x4c00180000⟩
def height (a : Fin lang.size) := Packed.digit 0x60c162c50b16285091428489103058b142848910203870c284880e1828a12203860a244080e1c3060a142040618285081018304080840608080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x103020c0820604181040c0830208103040c103020c08102081820604083040c103020c103040c103040c0830208103040c103040c0820608180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨7,by decide +kernel⟩
private theorem answer1 : Occurs Tests.p1 lang.T lang.mask := ⟨38,by decide +kernel⟩
private theorem answer2 : Occurs Tests.p2 lang.T lang.mask := ⟨9,by decide +kernel⟩
private theorem answer3 : ¬Occurs Tests.p3 lang.T lang.mask := by decide +kernel
private theorem answer4 : ¬Occurs Tests.p11 lang.T lang.mask := by decide +kernel
private theorem answer5 : Occurs Tests.p14 lang.T lang.mask := ⟨0,by decide +kernel⟩
private theorem answer6 : Occurs Tests.p15 lang.T lang.mask := ⟨0,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=13 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n2).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n3).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n11).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n17).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n18).eval lang.T lang.mask := if_pos answer5
    _ = 13 := if_pos answer6
end C013
namespace C014
def lang : Language := ⟨66,by decide,⟨0x600180000c0030000180060000004001010204082040000202041000404082000010004040810208002000c183000c00000000030600000,0x20c07ef9eb76cd5a3378edd3970c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0x20b05e80fb75cb4d1978952182ec98c07eedd1e3a58a8e1a99b35284c23e7ab158c16e5c3466a94a3442848304a139c36488880e04021203c305,0x1f407b05fb976e1e3a68d99b76ac173258c552f50b53ab529532348851203c7ce1d3660b1a28649172054793223050e103430b0a243830804100,0x20bf80f5f3c74edc396ed5b3368c592f60b572b58a55275099225448d09f4074f1b3864d173054b13284490f203470b18245071014304040c001⟩,0x64000600000⟩
def height (a : Fin lang.size) := Packed.digit 0x60c162c50b16285091428489103058b142848910203870c284880e1828a12203860a244080e1c3060a142040618285081018304080840608080 a.val
def via (a : Fin lang.size) : I4 := ⟨Packed.digit 0x103020c0820604181040c0830208103040c103020c08102081820604083040c103020c103040c103040c0830208103040c103040c0820608180 a.val % 4,Nat.mod_lt _ (by decide)⟩
theorem connected : Connected lang.T := connected_of_parents _ 0 height via (by decide +kernel) (by decide +kernel)
private theorem answer0 : Occurs Tests.p0 lang.T lang.mask := ⟨7,by decide +kernel⟩
private theorem answer1 : Occurs Tests.p1 lang.T lang.mask := ⟨38,by decide +kernel⟩
private theorem answer2 : Occurs Tests.p2 lang.T lang.mask := ⟨2,by decide +kernel⟩
private theorem answer3 : ¬Occurs Tests.p3 lang.T lang.mask := by decide +kernel
private theorem answer4 : ¬Occurs Tests.p11 lang.T lang.mask := by decide +kernel
private theorem answer5 : ¬Occurs Tests.p14 lang.T lang.mask := by decide +kernel
private theorem answer6 : Occurs Tests.p16 lang.T lang.mask := ⟨22,by decide +kernel⟩
theorem identified : Tests.tree.eval lang.T lang.mask=14 := by
  calc
    Tests.tree.eval lang.T lang.mask = (Tests.n1).eval lang.T lang.mask := if_pos answer0
    _ = (Tests.n2).eval lang.T lang.mask := if_pos answer1
    _ = (Tests.n3).eval lang.T lang.mask := if_pos answer2
    _ = (Tests.n11).eval lang.T lang.mask := if_neg answer3
    _ = (Tests.n17).eval lang.T lang.mask := if_neg answer4
    _ = (Tests.n19).eval lang.T lang.mask := if_neg answer5
    _ = 14 := if_pos answer6
end C014
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C010.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C011.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C012.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C013.identified
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.C014.identified
