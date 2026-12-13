import FrontierFastPalette
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H02
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def B : Packed.Codes := ⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda35448d2254c9d42954ad0a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩
abbrev T := B.table 88
theorem same : archived 2=T := by
  have h : ∀ a r,(archived 2).next a r=T.next a r := by decide +kernel
  have t : ∀ a,(archived 2).tag a=T.tag a := by decide +kernel
  exact congrArg₂ Table.mk (funext t) (funext fun a=>funext (h a))
def forest : FacetForest 88 := ⟨(fun i=>(#[0,0,0,0,4,4,6,6,8,8,4,4,6,6,14,14,16,16,18,18,20,20,8,8,14,14,16,16,28,28,30,30,32,32,18,18,28,28,38,38,28,28,18,18,20,20,30,30,38,38,30,30,20,20,32,32,28,28,30,30,60,60,62,62,64,64,18,18,20,20,60,60,62,62,74,74,76,76,64,64,74,74,76,76,84,84,84,84])[i.val]!),(fun i=>(#[0,1,1,2,0,1,0,1,0,1,1,2,1,2,0,1,0,1,0,1,0,1,1,2,1,2,1,2,0,1,0,1,0,1,1,2,1,2,0,1,3,2,3,2,1,2,1,2,1,2,3,2,3,2,1,2,4,3,4,3,0,1,0,1,0,1,4,3,4,3,1,2,1,2,0,1,0,1,1,2,1,2,1,2,0,1,1,2])[i.val]!),(fun i=>(#[0,3,1,3,0,3,0,3,0,3,1,3,1,3,0,3,0,3,0,3,0,3,1,3,1,3,1,3,0,3,0,3,0,3,1,3,1,3,0,0,3,0,3,0,1,3,1,3,1,1,3,0,3,0,1,3,3,1,3,1,0,3,0,3,0,3,3,1,3,1,1,3,1,3,0,3,0,3,1,3,1,3,1,3,0,3,1,3])[i.val]!)⟩
theorem forest_ok : forest.Check T := by decide +kernel
def field : Nat := 0x2244891204078f1c388101e3c68d18303870c1870e1a3460c12244081428387122458b12243870c18408162c4080c1850a12244080a14204060c3870c182850810102020418304080810000000
def facet (a : State) := Packed.digit field a.val
theorem label : ∀ a,forest.label a=facet a := by decide +kernel
def away : State→List (Fin 3) := (fun i=>(#[[],[2],[0],[2,0],[1,2],[2,1,2],[1,2,0],[2,1,2,0],[1,2,1,2],[1,2,1,2,0],[0,1,2],[2,0,1,2],[0,1,2,0],[2,0,1,2,0],[1,2,0,1,2],[2,1,2,0,1,2],[1,2,0,1,2,0],[2,1,2,0,1,2,0],[1,2,1,2,0,1,2],[2,1,2,1,2,0,1,2],[1,2,1,2,0,1,2,0],[2,1,2,1,2,0,1,2,0],[0,1,2,1,2],[0,1,2,1,2,0],[0,1,2,0,1,2],[2,0,1,2,0,1,2],[0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2],[2,0,1,2,1,2,0,1,2],[0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,1,2,0,1,2],[2,1,2,0,1,2,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0],[2,0,1,2,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,1,2,0,1,2,0],[2,1,2,0,1,2,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0]])[i.val]!)
theorem routes : ∀ a,PathVertices.walkAway T a (away a)=0 := by decide +kernel
theorem stays : ∀ a r,guard a → r≠3 → guard (T.next a r) := by decide +kernel
theorem symmetric_facet : ∀ a,facet (T.next a 3)=facet a := by decide +kernel
def word : Fin 9→Nat := (fun i=>(#[0,16,32,48,4096,4128,8192,8208,12288])[i.val]!)
def mask (i : Fin 9) (a : State) := (word i).testBit (facet a)
def fields : Fin 9→Nat := (fun i=>(#[0xf403d7af4025009468d1a352804a012a51a3468d4a012800001e807a0000000f403d7a01e80000003d00f400000940251a3468d4a94025009468d1a352804a01ebd7a01e800000000,0xf403d7af4025009468d1a3d2804e012a51a3468f4a013800001e807a0000000f403d7e01f8000000440110000009402d1a34b1a4ac402500b468d2c692806201ec87a024000000000,0xf403d7af4025009468f1a353804a012a51a3c68d4e012800001f807e0000001100447a01e80000003d00f400000b40252c6868d629402d0094b1a1a358804a0243d9001e800000000,0xf403d7af4025009468f1a3d3804e012a51a3c68f4e013800001f807e0000001100447e01f800000044011000000b402d2c68b1a62c402d00b4b1a2c69880620244890024000000000,0xf40487b2002500c468d34592805a012b11a34d164a016800001e807a0000000f403d8802200000003f00fc00000940271a3478d4a94025009c68d1e352804a01ebd7a01e800000000,0xf40487b2002500c468f34593805a012b11a3cd164e016800001f807e0000001100448802200000003f00fc00000b40272c6878d629402d009cb1a1e358804a0243d9001e800000000,0x12003d90f40310094d161a356804a018a5345868d5a012800002200880000000fc03f7a01e80000003d00f4000009c0251e3468d4a94027009478d1a352804a01ebd7a01e800000000,0x12003d90f40310094d161a3d6804e018a5345868f5a013800002200880000000fc03f7e01f8000000440110000009c02d1e34b1a4ac402700b478d2c692806201ec87a024000000000,0x120048912003100c4d1634596805a018b13458d165a016800002200880000000fc03f8802200000003f00fc000009c0271e3478d4a94027009c78d1e352804a01ebd7a01e800000000])[i.val]!)
theorem clear : ∀ i a,guard a → mask i a=false := by decide +kernel
theorem bind (i) : ConvexRegions.EndpointMarks.erased T (word i)=mask i := by
  funext a;change (word i).testBit (facetNumber T a)=(word i).testBit (facet a)
  rw [←forest.label_eq forest_ok a,label]
theorem checks (i) : Packed.allBelow (Packed.checkAt B Coded.B Coded.bits field (word i) (fields i)) 88=true := by
  fin_cases i
  all_goals decide +kernel
theorem geometry (i : Fin 9) : Realized 2 (word i) := by
  apply exact_realization same (bind i) (Coded.reader B field (word i) (fields i) (checks i))
  · intro a;unfold mask;rw [symmetric_facet]
  · exact clear i
  · exact stays
  · exact fun a=>⟨_,routes a⟩
def row : RowData 2 := ⟨9,word,fun a b=>(by decide +kernel : ∀ i k,word i=word k → i=k) a b,geometry⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H02
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H02.same
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H02.bind
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H02.geometry
