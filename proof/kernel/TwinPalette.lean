import FrontierPaletteLaw
import TwinMaterialChecks
import E08MaterialFields
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Palette88
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def code : Fields.TableCode := ⟨7,0x60c183060c183060c183060c183060c18304081020408102040810204081020408102020408102040810204081020408102040810000000000000000000000000000000000000000000000000,0xaf5aad3a94a7cea3426c88f1a2cc972a4c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a94264888c16284901e386880e182840608080,0x86d614180fdf3d78edd3970ddb3466c98b0af56a53a54684f9d3664b9526b488f1a2c45eb96ac56a94a84e992a446851203e78e9c346cc982e407911c34a162a4c9080e1828c16284830808080,0xad5ead4a74a8d09f3a6cc972a4c88f1a2c444bd72d58ad529509d325488d0a03e78e9c850603f7cf5e3b74e5c376d0dab466c98b02c54a13246cd19305c88f203868b182848406080880e18280,0x375aad4a74a8d09f3a6cc972a4c88f1a2c4350a0c07ef9ebc76e9cb86ed9ab466c98b05cbd5aa5ab132548a542746890a03e78e9caf0cc192e58a9426488901e3868c16284880e182840608080⟩
abbrev T := code.table 88
def bits : Nat := 0x8000080000fff80f800000
abbrev mask := (Fields.marks bits : Fin 88→Bool)
def part : Fin 88→Fin 2 := (fun i=>(#[0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,1,1,0,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])[i.val]!)
theorem closed : ∀ a r,r≠3 ∨ mask a=true → part (T.next a r)=part a := by decide +kernel
def r0 : Fin 88→Fin 85 := (fun i=>(#[0,0,0,1,2,0,0,3,4,0,0,5,6,0,0,7,8,0,0,0,0,9,10,0,0,0,11,12,13,14,15,17,18,19,20,21,22,24,25,26,28,29,31,32,33,34,35,36,37,38,39,41,42,43,44,45,47,48,49,51,52,54,55,56,57,58,59,60,61,62,63,65,66,67,68,70,71,72,74,75,77,78,79,80,81,82,83,84])[i.val]!)
def read0 : InternalMap T Palette.T (slice part mask 0) Palette.mask := ⟨r0,by decide +kernel,by decide +kernel,by decide +kernel⟩
def r1 : Fin 88→Fin 19 := (fun i=>(#[0,1,2,0,0,3,4,0,0,5,6,0,0,7,8,0,0,9,10,11,12,0,0,13,14,15,0,0,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18])[i.val]!)
def read1 : InternalMap T Additional.T (slice part mask 1) Additional.mask := ⟨r1,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem law : MaterialLaw T mask := by
  apply law_of_partition T mask part closed
  intro j;fin_cases j
  · exact Palette.law.pull read0
  · exact (law_of_points Additional.arithmetic Additional.closure Additional.sections Additional.spheres).pull read1
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Palette88
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Palette88.law
