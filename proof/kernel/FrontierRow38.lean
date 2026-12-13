import FrontierFastPalette
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H38
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def B : Packed.Codes := ⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0xab52bd6a3429d29d3e5ca9b323c693221c28b120417af1fbe72e1dba6cddab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284090a103860200182,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩
abbrev T := B.table 88
theorem same : archived 38=T := by
  have h : ∀ a r,(archived 38).next a r=T.next a r := by decide +kernel
  have t : ∀ a,(archived 38).tag a=T.tag a := by decide +kernel
  exact congrArg₂ Table.mk (funext t) (funext fun a=>funext (h a))
def forest : FacetForest 88 := ⟨(fun i=>(#[0,0,0,0,4,4,4,4,8,8,4,4,4,4,14,14,16,16,18,18,20,20,8,8,14,14,16,16,28,28,30,30,32,32,18,18,28,28,38,38,40,40,42,42,20,20,30,30,38,38,40,40,42,42,32,32,40,40,40,40,60,60,60,60,64,64,42,42,42,42,60,60,60,60,74,74,74,74,64,64,74,74,74,74,84,84,84,84])[i.val]!),(fun i=>(#[0,1,1,2,0,1,1,2,0,1,1,2,2,3,0,1,0,1,0,1,0,1,1,2,1,2,1,2,0,1,0,1,0,1,1,2,1,2,0,1,0,1,0,1,1,2,1,2,1,2,3,4,3,4,1,2,1,2,2,3,0,1,1,2,0,1,1,2,2,3,1,2,2,3,0,1,1,2,1,2,1,2,2,3,0,1,1,2])[i.val]!),(fun i=>(#[0,3,0,3,0,3,0,3,0,0,1,3,1,3,0,3,0,3,0,3,0,3,1,1,1,3,1,3,0,3,0,3,0,3,1,3,1,3,0,3,0,3,0,3,1,3,1,3,1,3,1,3,1,3,1,0,1,3,0,3,0,3,0,3,0,0,1,3,0,3,1,3,1,3,0,3,0,3,1,1,1,3,1,3,0,3,0,3])[i.val]!)⟩
theorem forest_ok : forest.Check T := by decide +kernel
def field : Nat := 0x20408101e3c78f1c3878f1e3c68d1a3460c183070e1a3468d162c58b122460c162c50a1020306183058b14283870a144891020387081018304083060a14204060c081020410202040810000000
def facet (a : State) := Packed.digit field a.val
theorem label : ∀ a,forest.label a=facet a := by decide +kernel
def away : State→List (Fin 3) := (fun i=>(#[[],[2],[0],[2,0],[1,2],[2,1,2],[1,2,0],[2,1,2,0],[1,2,1,2],[1,2,1,2,0],[0,1,2],[2,0,1,2],[0,1,2,0],[2,0,1,2,0],[1,2,0,1,2],[2,1,2,0,1,2],[1,2,0,1,2,0],[2,1,2,0,1,2,0],[1,2,1,2,0,1,2],[2,1,2,1,2,0,1,2],[1,2,1,2,0,1,2,0],[2,1,2,1,2,0,1,2,0],[0,1,2,1,2],[0,1,2,1,2,0],[0,1,2,0,1,2],[2,0,1,2,0,1,2],[0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2],[2,0,1,2,1,2,0,1,2],[0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,1,2,0,1,2],[2,1,2,0,1,2,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0],[2,0,1,2,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,1,2,0,1,2,0],[2,1,2,0,1,2,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0]])[i.val]!)
theorem routes : ∀ a,PathVertices.walkAway T a (away a)=0 := by decide +kernel
theorem stays : ∀ a r,guard a → r≠3 → guard (T.next a r) := by decide +kernel
theorem symmetric_facet : ∀ a,facet (T.next a 3)=facet a := by decide +kernel
def word : Fin 7→Nat := (fun i=>(#[0,8,16,128,144,256,264])[i.val]!)
def mask (i : Fin 7) (a : State) := (word i).testBit (facet a)
def fields : Fin 7→Nat := (fun i=>(#[0xf403d7af4025009468d1a352804a012a51a3468d4a012800001e807a0000000f403d7a01e80000003d00f400000940251a3468d4a94025009468d1a352804a01ebd7a01e800000000,0xf403d7af4025009468d1a352804a012a51a3468d4a012800001e807a0000000f403d7a01e800000048012000000940311a3cd164eb402500c468f34593805a01fc47e022000000000,0xf403d7af4025009468d1a352804a012a51a3468d4a012800001e807a0000001200487a01e80000003d00f400000c4025345868f5a9c0310094d161a3d6804e0223f8801f800000000,0xf403d7af4025009468d1a352804a012a51a3468d4a192880a1de807a1000004f403d7a01e8a0000654014c18902945bc1a34a0d4a9402500ac68d26352804a01ebd7a01e800000000,0xf403d7af4025009468d1a352804a012a51a3468d4a192880a1de807a1000005200487a01e8a0000654014c18902c45bc3458a0f5a9c03100acd16263d6804e0223f8801f800000000,0xf403d7af4025009468d1a352804a012a51a3468d4a212860e15e807a2800019500537a01e84000013d00f448316f00a5283468d4a9402b009498d1a352804a01ebd7a01e800000000,0xf403d7af4025009468d1a352804a012a51a3468d4a212860e15e807a2800019500537a01e840000148012048316f00b1283cd164eb402b00c498f34593805a01fc47e022000000000])[i.val]!)
theorem clear : ∀ i a,guard a → mask i a=false := by decide +kernel
theorem bind (i) : ConvexRegions.EndpointMarks.erased T (word i)=mask i := by
  funext a;change (word i).testBit (facetNumber T a)=(word i).testBit (facet a)
  rw [←forest.label_eq forest_ok a,label]
theorem checks (i) : Packed.allBelow (Packed.checkAt B Coded.B Coded.bits field (word i) (fields i)) 88=true := by
  fin_cases i
  all_goals decide +kernel
theorem geometry (i : Fin 7) : Realized 38 (word i) := by
  apply exact_realization same (bind i) (Coded.reader B field (word i) (fields i) (checks i))
  · intro a;unfold mask;rw [symmetric_facet]
  · exact clear i
  · exact stays
  · exact fun a=>⟨_,routes a⟩
def row : RowData 38 := ⟨7,word,fun a b=>(by decide +kernel : ∀ i k,word i=word k → i=k) a b,geometry⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H38
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H38.same
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H38.bind
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H38.geometry
