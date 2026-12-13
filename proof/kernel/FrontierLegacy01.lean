import FrontierLegacyView
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.L01
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def reference : Small.Reference := .inl (.inl (.inl (.inl 2)))
def B : Packed.Codes := ⟨0x3060010102080020204100000c003000000006001800008081040010102080030600000,0x56a94a84e992a446890a03e78e9c36449132854b173064d101e3868c16284880e182840608080,0x56a932540a541f3c68ca7488cc17208909d3858a8f1c2849b284c407084888d180c10b0c14080,0x56a55275099225448d09f4074f1b3860b1a2864917225498f203470b18284090c1c2830804100,0x54ad4294e9532348851203c7ce1d3664d173054b1328449101c3c60d16245071014304040c001⟩
abbrev packed := B.table 44
def mask (a : Fin 44) := (0x3180:Nat).testBit (Packed.digit 0x56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 a.val)
theorem tab : (rowTable 2)=packed := by
  have t : ∀ a,(rowTable 2).tag a=packed.tag a := by decide +kernel
  have e : ∀ a r,(rowTable 2).next a r=packed.next a r := by decide +kernel
  exact congrArg₂ Table.mk (funext t) (funext fun a=>funext (e a))
theorem bits : (ownerBit 2)=mask := funext (by decide +kernel : ∀ a,(ownerBit 2) a=mask a)
theorem conn : Connected packed := by
  apply connected_of_parents packed 0 (fun a=>Packed.digit 0x224078e1e3868c162858e1a3058c162450a162c50a122440a12203860a203860a101840608080 a.val) (fun a=>⟨Packed.digit 0x608181020c1030404182060808302001800608103020c0820608181020c103040c0820608180 a.val % 4,Nat.mod_lt _ (by decide)⟩)
  · decide +kernel
  · decide +kernel
def view : LegacyView (Small.refBody reference) 1 where
  size := 44
  root := 0
  T := rowTable 2
  mark := ownerBit 2
  ok := row_valid 2
  packet := row_packets 2
  symmetric := row_symmetric 2
  walls := row_supports 2 0
  recover := family_recovered (row_packets 2) (all_convex_owners 2 0)
  physicalEq := (E01.literal_family_eq 2).trans (manuscript_family 2)
  connected := by rw [tab];exact conn
  decoder := by rw [tab,bits];exact readFull B 44 raw001 0x56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 0x3180 0x56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.L01
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.L01.view
