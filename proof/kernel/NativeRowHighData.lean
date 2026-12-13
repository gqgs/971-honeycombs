import MarkedNativeEvidence
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.High
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
abbrev T := MixedBatch73M0S04Cols.rows 1
abbrev valid := (MixedBatch73M0S04Cols.firstRanks 1).1
abbrev pk := MixedBatch73M0S04.packets 1
def fast : Table (Fin 66) := ⟨(fun i=>(#[0,0,0,3,3,0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,0,2,1,1,2,0,2,1,1,2,0,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,3,0,3,0,0,3,0,3,0,0])[i.val]!),(fun i=>(#[![0,5,0,1],![1,6,2,0],![2,15,1,3],![3,16,4,2],![4,33,3,4],![5,0,7,6],![6,1,9,5],![7,7,5,8],![8,8,11,7],![9,17,6,10],![10,18,13,9],![11,27,8,12],![12,28,14,11],![13,39,10,14],![14,40,12,13],![15,2,17,16],![16,3,19,15],![17,9,15,18],![18,10,21,17],![19,34,16,20],![20,35,23,19],![21,41,18,22],![22,42,25,21],![23,51,20,24],![24,52,26,23],![25,56,22,26],![26,57,24,25],![27,11,27,28],![28,12,29,27],![29,43,28,30],![30,44,31,29],![31,61,30,32],![32,62,32,31],![33,4,34,33],![34,19,33,35],![35,20,36,34],![36,53,35,37],![37,54,38,36],![38,38,37,38],![39,13,41,40],![40,14,43,39],![41,21,39,42],![42,22,45,41],![43,29,40,44],![44,30,47,43],![45,58,42,46],![46,59,49,45],![47,63,44,48],![48,64,50,47],![49,49,46,50],![50,50,48,49],![56,23,53,52],![57,24,55,51],![58,36,51,54],![59,37,54,53],![60,60,52,55],![51,25,58,57],![52,26,60,56],![53,45,56,59],![54,46,59,58],![55,55,57,60],![61,31,63,62],![62,32,65,61],![63,47,61,64],![64,48,64,63],![65,65,62,65]])[i.val]!)⟩
theorem table_eq : T=fast := by
  have go : ∀ a r,T.next a r=fast.next a r := by decide +kernel
  have tags : ∀ a,T.tag a=fast.tag a := by decide +kernel
  exact congrArg₂ Table.mk (funext tags) (funext fun a=>funext (go a))
def forest : FacetForest 66 := ⟨(fun i=>(#[0,0,2,2,4,0,0,7,7,9,9,11,11,13,13,2,2,9,9,19,19,21,21,23,23,23,23,11,11,29,29,31,31,4,19,19,36,36,38,13,13,21,21,29,29,36,36,47,47,49,49,23,23,36,36,55,23,23,36,36,55,31,31,47,47,65])[i.val]!),(fun i=>(#[0,1,0,1,0,1,2,0,1,0,1,0,1,0,1,1,2,1,2,0,1,0,1,0,1,3,4,1,2,0,1,0,1,1,1,2,0,1,0,1,2,1,2,1,2,3,4,0,1,0,1,1,2,1,2,0,2,3,2,3,1,1,2,1,2,0])[i.val]!),(fun i=>(#[0,3,0,3,0,1,3,0,3,0,3,0,3,0,3,1,3,1,3,0,3,0,3,0,3,1,3,1,3,0,3,0,3,1,1,3,0,3,0,1,3,1,3,1,3,1,3,0,3,0,3,1,3,1,3,0,0,3,0,3,0,1,3,1,3,0])[i.val]!)⟩
def mask (a : Fin 66) := (274877906944:Nat).testBit a.val
abbrev marks := ConvexRegions.EndpointMarks.erased T 8192
theorem bind : marks=mask := by
  funext a;change erased T 8192 a=mask a;rw [table_eq];unfold erased
  rw [←forest.label_eq (by decide +kernel : forest.Check fast) a]
  exact (by decide +kernel : ∀ a,Nat.testBit 8192 (forest.label a)=mask a) a
def read : Fin 66→Fin 66 := (fun i=>(#[0,0,0,3,3,0,0,0,0,0,3,0,3,3,3,0,16,0,16,19,19,19,19,16,0,16,0,0,16,19,19,16,0,16,19,19,16,52,55,16,16,19,19,19,19,16,2,16,0,1,0,3,0,3,24,0,3,0,3,15,0,3,0,3,0,0])[i.val]!)
theorem tags : ∀ a,T.tag a=E04.T.tag (read a) := by rw [table_eq,E04.table_eq];decide +kernel
theorem bits : ∀ a,mask a=E04.Word8192.mask (read a) := by decide +kernel
theorem sym : erasedSymmetric (V:=T) mask := by rw [table_eq];unfold erasedSymmetric;decide +kernel
def probe : Probe := .ask [3,2,1,3,2,1,3,2,3,2] 0 true (.ask [] 0 false (.leaf true) (.leaf false)) (.leaf false)
theorem accepts : probe.run T mask 0=true := by rw [table_eq];decide +kernel
theorem routes : ∀ a,PathVertices.walkAway T a (E04.away a)=0 := by rw [table_eq];decide +kernel
theorem to_zero : ∀ a,stateWalk T a ((E04.away a).map Fin.succ)=0 := by rw [table_eq];decide +kernel
theorem from_zero : ∀ a,stateWalk T 0 (E04.route a)=a := by rw [table_eq];decide +kernel
def intact (a : Fin 66) := (161:Nat).testBit a.val=true
instance (a : Fin 66) : Decidable (intact a) := by unfold intact;infer_instance
theorem off : ∀ a,intact a → mask a=false := by decide +kernel
theorem stay : ∀ a r,intact a → r≠3 → intact (T.next a r) := by rw [table_eq];decide +kernel
abbrev P := E04.Word8192.P.pull read
abbrev K := E04.Word8192.K
abbrev D := E04.Word8192.D
def stepCheck (a : Fin 66) := ∀ r : I4,r≠3 ∨ mask a=true → ∀ i : Fin (P.size (fast.next a r)),
  ∃ h : P.back a r i.val<P.size a,D.target (P.read (fast.next a r) i) (code true fast a r)=(P.read a ⟨_,h⟩).val
instance (a : Fin 66) : Decidable (stepCheck a) := by unfold stepCheck;infer_instance
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.High
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.High.table_eq
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.High.bind
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.High.tags
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.High.bits
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.High.accepts
