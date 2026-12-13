import FrontierFastPalette
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H55
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def B : Packed.Codes := ⟨0xc003060c0020008081020410004001020204081040010000001800600000000c00306001800000003000c00000080020204081040800200080810204100040018306001800000000,0x40c0010c1c20512226cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed962d5cbd83164cda35448d2254c9d42954ad0a03e78e9c3668c982e58a9426488901e3868c162a7cea54e851ad5ea55,0xab52bd69b325ca83029d2a341fbe7af1ab456aa7ce93223c666c94a842822c476e93a63e78a948709cb862c0e9c2649bb65eb92a4224078e12216ac4688d9a32603860a10b961a3058a0200182,0xab4ebd1ad3ea4ea5425c99b1e645950e4428d11fbd82ee0397cdde3674e19b16abda2d64b182e529d5a5548d4224c90f9d426d0193c5ce1634609912a3ca0d242c80a1c30385120c4010c00202,0xad5ea55a54e8519d3e64d952e4498d1e245850e0417cfde3d74edc396cdda3564cd8315cbd62d54ad4294c9d225448d0213c7ce1d346cc192c5ca15244c8111c3c60d142c4090c1c205040c001⟩
abbrev T := B.table 88
theorem same : archived 55=T := by
  have h : ∀ a r,(archived 55).next a r=T.next a r := by decide +kernel
  have t : ∀ a,(archived 55).tag a=T.tag a := by decide +kernel
  exact congrArg₂ Table.mk (funext t) (funext fun a=>funext (h a))
def forest : FacetForest 88 := ⟨(fun i=>(#[0,0,0,0,4,4,6,6,8,8,4,4,6,6,14,14,16,16,18,18,20,20,8,8,14,14,16,16,28,28,30,30,32,32,18,18,28,28,38,38,28,28,18,18,20,20,30,30,38,38,30,30,20,20,32,32,28,28,30,30,60,60,62,62,8,8,18,18,20,20,60,60,62,62,4,4,6,6,8,8,4,4,6,6,0,0,0,0])[i.val]!),(fun i=>(#[0,1,1,2,0,1,0,1,0,1,1,2,1,2,0,1,0,1,0,1,0,1,1,2,1,2,1,2,0,1,0,1,0,1,1,2,1,2,0,1,3,2,3,2,1,2,1,2,1,2,3,2,3,2,1,2,4,3,4,3,0,1,0,1,2,3,4,3,4,3,1,2,1,2,3,2,3,2,1,2,2,1,2,1,2,1,3,2])[i.val]!),(fun i=>(#[0,3,1,3,0,3,0,3,0,3,1,3,1,3,0,3,0,3,0,3,0,3,1,3,1,3,1,3,0,3,0,3,0,3,1,3,1,3,0,0,3,0,3,0,1,3,1,3,1,1,3,0,3,0,1,3,3,1,3,1,0,3,0,3,1,3,3,1,3,1,1,3,1,3,3,1,3,1,0,3,3,0,3,0,3,0,3,1])[i.val]!)⟩
theorem forest_ok : forest.Check T := by decide +kernel
def field : Nat := 0x408081060c102020468d18303870c181831a3460c12244081428387122458b12243870c18408162c4080c1850a12244080a14204060c3870c182850810102020418304080810000000
def facet (a : State) := Packed.digit field a.val
theorem label : ∀ a,forest.label a=facet a := by decide +kernel
def away : State→List (Fin 3) := (fun i=>(#[[],[2],[0],[2,0],[1,2],[2,1,2],[1,2,0],[2,1,2,0],[1,2,1,2],[1,2,1,2,0],[0,1,2],[2,0,1,2],[0,1,2,0],[2,0,1,2,0],[1,2,0,1,2],[2,1,2,0,1,2],[1,2,0,1,2,0],[2,1,2,0,1,2,0],[1,2,1,2,0,1,2],[2,1,2,1,2,0,1,2],[1,2,1,2,0,1,2,0],[2,1,2,1,2,0,1,2,0],[0,1,2,1,2],[0,1,2,1,2,0],[0,1,2,0,1,2],[2,0,1,2,0,1,2],[0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2],[2,0,1,2,1,2,0,1,2],[0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,1,2,0,1,2],[2,1,2,0,1,2,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0],[2,0,1,2,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,1,2,0,1,2,0],[2,1,2,0,1,2,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0]])[i.val]!)
theorem routes : ∀ a,PathVertices.walkAway T a (away a)=0 := by decide +kernel
theorem stays : ∀ a r,guard a → r≠3 → guard (T.next a r) := by decide +kernel
theorem symmetric_facet : ∀ a,facet (T.next a 3)=facet a := by decide +kernel
def word : Fin 9→Nat := (fun i=>(#[0,16,32,48,4096,4128,8192,8208,12288])[i.val]!)
def mask (i : Fin 9) (a : State) := (word i).testBit (facet a)
def fields : Fin 9→Nat := (fun i=>(#[0xf403d7af4025009468d1a352804a012a51a3468d4a012800001e807a0000000f403d7a01e80000003d00f400000940251a3468d4a94025009468d1a352804a01ebd7a01e800000000,0xf403e7af8025009868d1c392804c012a61a3470e4a013000001e807a0000000f403d7c01f000000043010c000009402c1a34a954ab002500b068d2a552805801ec37a021800000000,0xf803d7cf4026009470e1a353004a013251c3868d4c012800001f007c00000010c0437a01e80000003d00f400000b00252a5468d589402c0094a951a356004a021bd8601e800000000,0xf803e7cf8026009870e1c393004c013261c3870e4c013000001f007c00000010c0437c01f000000043010c00000b002c2a54a9558b002c00b0a952a5560058021c386021800000000,0xf40437b0c02500b068d2a5528058012ac1a34a954a016000001e807a0000000f403d8602180000003e00f800000940261a3470e4a98025009868d1c392804c01ebe7a01f000000000,0xf80437d0c02600b070e2a55300580132c1c38a954c016000001f007c00000010c0438602180000003e00f800000b00262a5470e589802c0098a951c396004c021be8601f000000000,0x10c03d86f402c0094a951a356004a016252a5468d58012800002180860000000f803e7a01e80000003d00f400000980251c3868d4c94026009470e1a353004a01f3d7c01e800000000,0x10c03e86f802c0098a951c396004c016262a5470e58013000002180860000000f803e7c01f000000043010c000009802c1c38a954cb002600b070e2a553005801f437c021800000000,0x10c043870c02c00b0a952a55600580162c2a54a9558016000002180860000000f803e8602180000003e00f800000980261c3870e4c98026009870e1c393004c01f3e7c01f000000000])[i.val]!)
theorem clear : ∀ i a,guard a → mask i a=false := by decide +kernel
theorem bind (i) : ConvexRegions.EndpointMarks.erased T (word i)=mask i := by
  funext a;change (word i).testBit (facetNumber T a)=(word i).testBit (facet a)
  rw [←forest.label_eq forest_ok a,label]
theorem checks (i) : Packed.allBelow (Packed.checkAt B Coded.B Coded.bits field (word i) (fields i)) 88=true := by
  fin_cases i
  all_goals decide +kernel
theorem geometry (i : Fin 9) : Realized 55 (word i) := by
  apply exact_realization same (bind i) (Coded.reader B field (word i) (fields i) (checks i))
  · intro a;unfold mask;rw [symmetric_facet]
  · exact clear i
  · exact stays
  · exact fun a=>⟨_,routes a⟩
def row : RowData 55 := ⟨9,word,fun a b=>(by decide +kernel : ∀ i k,word i=word k → i=k) a b,geometry⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H55
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H55.same
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H55.bind
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.H55.geometry
