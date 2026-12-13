import FrontierFastPalette
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H53
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def B : Packed.Codes := ⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0x40c0010c1c20512226cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c162a7cea54e851ad5ea55,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩
abbrev T := B.table 88
theorem same : archived 53=T := by
  have h : ∀ a r,(archived 53).next a r=T.next a r := by decide +kernel
  have t : ∀ a,(archived 53).tag a=T.tag a := by decide +kernel
  exact congrArg₂ Table.mk (funext t) (funext fun a=>funext (h a))
def forest : FacetForest 88 := ⟨(fun i=>(#[0,0,0,0,4,4,6,6,8,8,4,4,6,6,14,14,16,16,18,18,20,20,8,8,14,14,16,16,28,28,30,30,32,32,18,18,28,28,38,38,40,40,42,42,20,20,30,30,38,38,50,50,52,52,32,32,40,40,50,50,60,60,62,62,8,8,42,42,52,52,60,60,62,62,4,4,6,6,8,8,4,4,6,6,0,0,0,0])[i.val]!),(fun i=>(#[0,1,1,2,0,1,0,1,0,1,1,2,1,2,0,1,0,1,0,1,0,1,1,2,1,2,1,2,0,1,0,1,0,1,1,2,1,2,0,1,0,1,0,1,1,2,1,2,1,2,0,1,0,1,1,2,1,2,1,2,0,1,0,1,2,3,1,2,1,2,1,2,1,2,3,2,3,2,1,2,2,1,2,1,2,1,3,2])[i.val]!),(fun i=>(#[0,3,1,3,0,3,0,3,0,3,1,3,1,3,0,3,0,3,0,3,0,3,1,3,1,3,1,3,0,3,0,3,0,3,1,3,1,3,0,3,0,3,0,3,1,3,1,3,1,3,0,3,0,3,1,3,1,3,1,3,0,3,0,3,1,3,1,3,1,3,1,3,1,3,3,1,3,1,0,3,3,0,3,0,3,0,3,1])[i.val]!)⟩
theorem forest_ok : forest.Check T := by decide +kernel
def field : Nat := 0x408081060c1020204891204078f1a3418322448101c3860c142878f1c3858b12243871a3460c162c4080c1850a12244080a14204060c3870c182850810102020418304080810000000
def facet (a : State) := Packed.digit field a.val
theorem label : ∀ a,forest.label a=facet a := by decide +kernel
def away : State→List (Fin 3) := (fun i=>(#[[],[2],[0],[2,0],[1,2],[2,1,2],[1,2,0],[2,1,2,0],[1,2,1,2],[1,2,1,2,0],[0,1,2],[2,0,1,2],[0,1,2,0],[2,0,1,2,0],[1,2,0,1,2],[2,1,2,0,1,2],[1,2,0,1,2,0],[2,1,2,0,1,2,0],[1,2,1,2,0,1,2],[2,1,2,1,2,0,1,2],[1,2,1,2,0,1,2,0],[2,1,2,1,2,0,1,2,0],[0,1,2,1,2],[0,1,2,1,2,0],[0,1,2,0,1,2],[2,0,1,2,0,1,2],[0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2],[2,0,1,2,1,2,0,1,2],[0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,1,2,0,1,2],[2,1,2,0,1,2,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0],[2,0,1,2,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,1,2,0,1,2,0],[2,1,2,0,1,2,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0]])[i.val]!)
theorem routes : ∀ a,PathVertices.walkAway T a (away a)=0 := by decide +kernel
theorem stays : ∀ a r,guard a → r≠3 → guard (T.next a r) := by decide +kernel
theorem symmetric_facet : ∀ a,facet (T.next a 3)=facet a := by decide +kernel
def word : Fin 9→Nat := (fun i=>(#[0,16,32,48,65536,65568,131072,131088,196608])[i.val]!)
def mask (i : Fin 9) (a : State) := (word i).testBit (facet a)
def fields : Fin 9→Nat := (fun i=>(#[0xf403d7af4025009468d1a352804a012a51a3468d4a012800001e807a0000000f403d7a01e80000003d00f400000940251a3468d4a94025009468d1a352804a01ebd7a01e800000000,0xf403f7afc025009c68d1e352804a012a71a3478d4a012800001e807a0000000f403d7a01e800000048012000000940311a34d164ab402500c468d34592805a01ec47a022000000000,0xfc03d7ef4027009478d1a352804a013a51e3468d4a012800001e807a0000001200487a01e80000003d00f400000c4025345868d5a940310094d161a356804a0223d8801e800000000,0xfc03f7efc027009c78d1e352804a013a71e3478d4a012800001e807a0000001200487a01e800000048012000000c40313458d165ab403100c4d1634596805a0224488022000000000,0xf40447b1002500b468d2c6928062012ad1a34b1a4a018800001e807a0000000f403d9002400000003d00f400000940251a3468f4a9c025009468d1a3d2804e01ebf7a01f800000000,0xfc0447f1002700b478d2c6928062013ad1e34b1a4a018800001e807a0000001200489002400000003d00f400000c4025345868f5a9c0310094d161a3d6804e0223f8801f800000000,0x11003d88f402d0094b1a1a358804a016a52c6868d62012800002400900000000f403d7a01e80000003d00f400000940251a3c68d4e94025009468f1a353804a01fbd7e01e800000000,0x11003f88fc02d009cb1a1e358804a016a72c6878d62012800002400900000000f403d7a01e800000048012000000940311a3cd164eb402500c468f34593805a01fc47e022000000000,0x110044891002d00b4b1a2c6988062016ad2c68b1a62018800002400900000000f403d9002400000003d00f400000940251a3c68f4e9c025009468f1a3d3804e01fbf7e01f800000000])[i.val]!)
theorem clear : ∀ i a,guard a → mask i a=false := by decide +kernel
theorem bind (i) : ConvexRegions.EndpointMarks.erased T (word i)=mask i := by
  funext a;change (word i).testBit (facetNumber T a)=(word i).testBit (facet a)
  rw [←forest.label_eq forest_ok a,label]
theorem checks (i) : Packed.allBelow (Packed.checkAt B Coded.B Coded.bits field (word i) (fields i)) 88=true := by
  fin_cases i
  all_goals decide +kernel
theorem geometry (i : Fin 9) : Realized 53 (word i) := by
  apply exact_realization same (bind i) (Coded.reader B field (word i) (fields i) (checks i))
  · intro a;unfold mask;rw [symmetric_facet]
  · exact clear i
  · exact stays
  · exact fun a=>⟨_,routes a⟩
def row : RowData 53 := ⟨9,word,fun a b=>(by decide +kernel : ∀ i k,word i=word k → i=k) a b,geometry⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H53
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H53.same
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H53.bind
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H53.geometry
