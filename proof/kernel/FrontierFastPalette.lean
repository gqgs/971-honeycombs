import FrontierRowRegistration
import FrontierPackedReader
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Coded
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def B : Packed.Codes := ⟨0x3060c183060c183060c183060c183060c183060c182040810204081020408102040810204081020408101020408102040810204081020408102040810204080000000000000000000000,0x54a74a8519f2e5499d36648850603f7d1e345890debc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284860a203840608080,0x3c56edd3970ddb3568cd93160bd72d58a94a84e992d4a54684f9d3664b95264478d16243a70a0c07ef9ea446890a03e78e9c3668c982e58a9328488901e3868b182038a12101860a04100,0x53a94a8d09f3a6cc972a4c88f1a2c4870a0c07ef9e94488d121407cf1d386cd19305cb1526488901e386bb74e5c376cd5a3364c582f5cb563c56a94a84e9928a123058710143020210180,0xca74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9e8b76e9cb86ed9ab466c98b05eb96ac56a94a84e992a34880fa24278c982e58e9c3668a9426488901e386d478284880e182840608080⟩
def bits : Nat := 0x1000001000001fffe01800
theorem same : B.table 85=Palette.T := by
  have t : ∀ a,(B.table 85).tag a=Palette.T.tag a := by decide +kernel
  have h : ∀ a r,(B.table 85).next a r=Palette.T.next a r := by decide +kernel
  exact congrArg₂ Table.mk (funext t) (funext fun a=>funext (h a))
theorem marks : (fun a : Fin 85=>bits.testBit a.val)=Palette.mask := by funext a;rfl
def reader (s : Packed.Codes) (facet word z : Nat)
    (h : Packed.allBelow (Packed.checkAt s B bits facet word z) 88=true) :
    InternalMap (s.table 88) Palette.T (fun a=>word.testBit (Packed.digit facet a.val)) Palette.mask :=
  same ▸ marks ▸ Packed.checked s B bits facet word z h
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Coded
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Coded.same
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Coded.reader
