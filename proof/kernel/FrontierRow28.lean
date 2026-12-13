import FrontierFastPalette
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H28
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def B : Packed.Codes := ⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890213a70f9e3260d9a2c5c9922a5078e224058a1a304880e182840608080,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩
abbrev T := B.table 88
theorem same : archived 28=T := by
  have h : ∀ a r,(archived 28).next a r=T.next a r := by decide +kernel
  have t : ∀ a,(archived 28).tag a=T.tag a := by decide +kernel
  exact congrArg₂ Table.mk (funext t) (funext fun a=>funext (h a))
def forest : FacetForest 88 := ⟨(fun i=>(#[0,0,0,0,4,4,4,4,8,8,4,4,4,4,14,14,14,14,18,18,18,18,8,8,14,14,14,14,28,28,28,28,32,32,18,18,28,28,38,38,40,40,42,42,18,18,28,28,38,38,50,50,52,52,32,32,40,40,50,50,60,60,62,62,64,64,42,42,52,52,60,60,62,62,74,74,74,74,64,64,74,74,74,74,84,84,84,84])[i.val]!),(fun i=>(#[0,1,1,2,0,1,3,4,0,1,1,2,2,3,0,1,1,2,0,1,1,2,1,2,1,2,2,3,0,1,1,2,0,1,1,2,1,2,0,1,0,1,0,1,2,3,2,3,1,2,0,1,0,1,1,2,1,2,1,2,0,1,0,1,0,1,1,2,1,2,1,2,1,2,0,1,3,4,1,2,1,2,2,3,0,1,1,2])[i.val]!),(fun i=>(#[0,3,1,3,0,3,1,3,0,3,1,3,0,3,0,3,0,3,0,3,0,3,1,0,1,3,1,3,0,3,0,3,0,0,1,3,1,3,0,3,0,3,0,3,1,3,1,3,1,3,0,3,0,3,1,1,1,3,1,3,0,3,0,3,0,3,1,3,1,3,1,3,1,3,0,3,1,3,1,0,1,3,0,3,0,3,0,3])[i.val]!)⟩
theorem forest_ok : forest.Check T := by decide +kernel
def field : Nat := 0x20408101e3c78f1c3878f1e3c68d183058b122470e1a3460c14284080c1858b14283870a1420412244080e1c28508103060a14285060c18304082040810183060c081020410202040810000000
def facet (a : State) := Packed.digit field a.val
theorem label : ∀ a,forest.label a=facet a := by decide +kernel
def away : State→List (Fin 3) := (fun i=>(#[[],[2],[0],[2,0],[1,2],[2,1,2],[1,2,0],[2,1,2,0],[1,2,1,2],[1,2,1,2,0],[0,1,2],[2,0,1,2],[0,1,2,0],[2,0,1,2,0],[1,2,0,1,2],[2,1,2,0,1,2],[1,2,0,1,2,0],[2,1,2,0,1,2,0],[1,2,1,2,0,1,2],[2,1,2,1,2,0,1,2],[1,2,1,2,0,1,2,0],[2,1,2,1,2,0,1,2,0],[0,1,2,1,2],[0,1,2,1,2,0],[0,1,2,0,1,2],[2,0,1,2,0,1,2],[0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2],[2,0,1,2,1,2,0,1,2],[0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,1,2,0,1,2],[2,1,2,0,1,2,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0],[2,0,1,2,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,1,2,0,1,2,0],[2,1,2,0,1,2,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0]])[i.val]!)
theorem routes : ∀ a,PathVertices.walkAway T a (away a)=0 := by decide +kernel
theorem stays : ∀ a r,guard a → r≠3 → guard (T.next a r) := by decide +kernel
theorem symmetric_facet : ∀ a,facet (T.next a 3)=facet a := by decide +kernel
def word : Fin 7→Nat := (fun i=>(#[0,256,1024,4096,5120,8192,8448])[i.val]!)
def mask (i : Fin 7) (a : State) := (word i).testBit (facet a)
def fields : Fin 7→Nat := (fun i=>(#[0xf403d7af4025009468d1a352804a012a51a3468d4a012800001e807a0000000f403d7a01e80000003d00f400000940251a3468d4a94025009468d1a352804a01ebd7a01e800000000,0xf403d7af4025009468d1a4d28056012a51a346944a05e0b0625e807a0800008f403da602a0c000053d00f42870c944251a3468d4a94025009468d1a352804a01ebd7a01e800000000,0xf403d7af402500946931a355804a012a51a5068d782d281120e980a83000014f403d7a01e82000023d00f438510943251a3468d4a94025009468d1a352804a01ebd7a01e800000000,0xfc0447f1002700b478d2c6928062013ad1e34b1a4a018800001e807a0000000f403d9002400000003d00f400000940251a3468d4a94025009468d1a352804a01ebd7a01e800000000,0xfc0447f1002700b47932c6958062013ad1e50b1a782d881120e980a83000014f403d9002402000023d00f438510943251a3468d4a94025009468d1a352804a01ebd7a01e800000000,0x11003f88fc02d009cb1a1e358804a016a72c6878d62012800002400900000000f403d7a01e80000003d00f400000940251a3468d4a94025009468d1a352804a01ebd7a01e800000000,0x11003f88fc02d009cb1a1e4d88056016a72c687946205e0b0626400900800008f403da602a0c000053d00f42870c944251a3468d4a94025009468d1a352804a01ebd7a01e800000000])[i.val]!)
theorem clear : ∀ i a,guard a → mask i a=false := by decide +kernel
theorem bind (i) : ConvexRegions.EndpointMarks.erased T (word i)=mask i := by
  funext a;change (word i).testBit (facetNumber T a)=(word i).testBit (facet a)
  rw [←forest.label_eq forest_ok a,label]
theorem checks (i) : Packed.allBelow (Packed.checkAt B Coded.B Coded.bits field (word i) (fields i)) 88=true := by
  fin_cases i
  all_goals decide +kernel
theorem geometry (i : Fin 7) : Realized 28 (word i) := by
  apply exact_realization same (bind i) (Coded.reader B field (word i) (fields i) (checks i))
  · intro a;unfold mask;rw [symmetric_facet]
  · exact clear i
  · exact stays
  · exact fun a=>⟨_,routes a⟩
def row : RowData 28 := ⟨7,word,fun a b=>(by decide +kernel : ∀ i k,word i=word k → i=k) a b,geometry⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H28
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H28.same
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H28.bind
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H28.geometry
