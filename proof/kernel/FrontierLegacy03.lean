import FrontierLegacyView
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.L03
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def reference : Small.Reference := .inl (.inl (.inl (.inl 10)))
def B : Packed.Codes := ⟨0x3060010102080020204100000c003000000006001800008081040010102080030600000,0x410308992a446890a03e78e9c36449132854b173064d101e3868c16284880e182a750a552b,0x56a932540a541f3c68ca7488cc17208909d3858a8f1c2849b284c407084888d180c10b0c14080,0x56a55275099225448d09f4074f1b3860b1a2864917225498f203470b18284090c1c2830804100,0x54ad4294e9532348851203c7ce1d3664d173054b1328449101c3c60d16245071014304040c001⟩
abbrev packed := B.table 44
def mask (a : Fin 44) := (0x3180:Nat).testBit (Packed.digit 0x56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 a.val)
theorem tab : (rowTable 10)=packed := by
  have t : ∀ a,(rowTable 10).tag a=packed.tag a := by decide +kernel
  have e : ∀ a r,(rowTable 10).next a r=packed.next a r := by decide +kernel
  exact congrArg₂ Table.mk (funext t) (funext fun a=>funext (e a))
theorem bits : (ownerBit 10)=mask := funext (by decide +kernel : ∀ a,(ownerBit 10) a=mask a)
theorem conn : Connected packed := by
  apply connected_of_parents packed 0 (fun a=>Packed.digit 0x2081840a102860e204860e2048a162450a162c50a122440a12203860a203860a101840608080 a.val) (fun a=>⟨Packed.digit 0xc10304041820608181020c10304041810608103020c0820608181020c103040c0820608180 a.val % 4,Nat.mod_lt _ (by decide)⟩)
  · decide +kernel
  · decide +kernel
def view : LegacyView (Small.refBody reference) 3 where
  size := 44
  root := 0
  T := rowTable 10
  mark := ownerBit 10
  ok := row_valid 10
  packet := row_packets 10
  symmetric := row_symmetric 10
  walls := row_supports 10 0
  recover := family_recovered (row_packets 10) (all_convex_owners 10 0)
  physicalEq := (E01.literal_family_eq 10).trans (manuscript_family 10)
  connected := by rw [tab];exact conn
  decoder := by rw [tab,bits];exact readFull B 44 raw003 0x56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 0x3180 0x56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.L03
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.L03.view
