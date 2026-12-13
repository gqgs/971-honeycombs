import MixedBatch73M0S08
import E08MaterialFields
import E08Row12Palette
import NativeRankZeroEdgeMirror
import NativeFlagLanguageComparison
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
abbrev State := Fin 132
abbrev archived := MixedBatch73M0S08Cols.rows 12
abbrev valid := (MixedBatch73M0S08Cols.firstRanks 12).1
abbrev literalMask (w : Nat) := ConvexRegions.EndpointMarks.erased archived w
abbrev fam (w : Nat) := groupFamily archived 0 valid (literalMask w)
def src : Fields.TableCode := ⟨8,0x3000303030000000303000201010200000200020101010102000200020201010101020002000000020101020000030003000000000300030300030000000003000303000300000000030003000000020002010101010202000002010102000201010200000200020101010102000200030303000300000000000303000000,0x838281807f7e7d7c7b7a797877767574737271706f6c6b6e6d68676a696463666561625e5d605f5a595c5b5758565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,0x8382797874736e6d626181806c6b567f7e605f504f7d7c77765e5d555446453c3b7b7a72716a694e4d444332317568673a3926706f5c5b4c4b302f201f66655a5938372e2d1a196463535242412524181758574a49403f1e1d16150e0d51363514130448472c2b0c0b3e3d34332a2923220a09030228271c1b12110807010021100f0605,0x817f837d827b807a7e7c797778757674727370716f6c6a6e686d666b6469636765605e625c615a5f585d575b595556535451524e4c504a4f484d474b4944424640453e433d413f3a383c363b3439333735302e322c312a2f282d272b29252623242122201e1f1c1d1b18161a1419121710150f13110c0a0e080d060b0509070304010200,0x828380817e7f7c7d7a7b7879767775737471726f706d6e6b6c696a67686566636461625f605d5e5b5c595a57585654555253514f504d4e4b4c494a47484546434441423f403d3e3b3c393a37383536333431322f302d2e2b2c292a27282624252223211f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060402030001⟩
abbrev T := src.table 132
def dst : Fields.TableCode := ⟨6,0xc30c30c30c30c30c30c30c2082082082082082082082041041041041041041041040000000000000000000000000000,0xffef7cefae78df6d74cf2c70beeb6aa6cae69689e48e28607de6da75c5d66585544d24503ce34c2ca2461481c40c2040,0xc2fbacb6baa9a279a59238bffbdefceb9e37db5d33cb175e72085f6586da5545d64d03d244a2091ce30d2c40c6141080,0xf3bebffbddf6e78cf2d74c6181f79d71b699617595513c2fbadb2baa9a279a592388e34c2d24503c92872051820440c0,0xfd14bcefae78df6d74cf2c703d0b6caeaa689e69648e28607de75c6da6585d65544fdfaebce34c2ca2481c61440c2040⟩
def bits : Nat := 0xe001c00000078000
theorem table_eq : archived=T := by
  have h : ∀ a r,archived.next a r=T.next a r := by decide +kernel
  have t : ∀ a,archived.tag a=T.tag a := by decide +kernel
  exact congrArg₂ Table.mk (funext t) (funext fun a=>funext (h a))
theorem dest_eq : dst.table 64=Combined.T := by
  have h : ∀ a r,(dst.table 64).next a r=Combined.T.next a r := by decide +kernel
  have t : ∀ a,(dst.table 64).tag a=Combined.T.tag a := by decide +kernel
  exact congrArg₂ Table.mk (funext t) (funext fun a=>funext (h a))
theorem marks_eq : (Fields.marks bits : Fin 64→Bool)=Combined.mask := rfl
def forest : FacetForest 132 := ⟨(fun i=>(#[0,0,2,2,4,0,0,7,7,9,9,11,11,13,13,2,2,9,9,19,19,21,21,23,23,25,25,11,11,29,29,31,31,4,19,19,36,36,38,13,13,21,21,29,29,45,45,47,47,49,49,23,23,36,36,55,55,57,57,59,59,25,25,45,45,55,55,67,67,59,59,31,31,47,47,75,75,67,67,79,79,38,57,57,84,84,86,49,49,67,67,67,67,84,84,84,84,97,97,59,59,59,59,84,84,84,84,107,107,107,107,79,79,84,84,115,115,86,107,107,120,120,97,97,107,107,115,115,120,120,130,130])[i.val]!),(fun i=>(#[0,1,0,1,0,1,2,0,1,0,1,0,1,0,1,1,2,1,2,0,1,0,1,0,1,0,1,1,2,0,1,0,1,1,1,2,0,1,0,1,2,1,2,1,2,0,1,0,1,0,1,1,2,1,2,0,1,0,1,0,1,1,2,1,2,1,2,0,1,3,4,1,2,1,2,0,1,3,4,0,1,1,1,2,0,1,0,1,2,1,2,2,3,3,4,4,5,0,1,1,2,2,3,1,2,2,3,0,1,1,2,1,2,5,6,0,1,1,1,2,0,1,1,2,2,3,1,2,1,2,0,1])[i.val]!),(fun i=>(#[0,3,0,3,0,1,3,0,3,0,3,0,3,0,3,1,3,1,3,0,3,0,3,0,3,0,3,1,3,0,3,0,3,1,1,3,0,3,0,1,3,1,3,1,3,0,3,0,3,0,3,1,3,1,3,0,3,0,3,0,3,1,3,1,3,1,3,0,3,1,3,1,3,1,3,0,3,1,3,0,3,1,1,3,0,3,0,1,0,1,3,0,3,1,3,0,3,0,0,1,3,0,3,1,3,0,3,0,3,0,3,1,3,1,3,0,3,1,1,3,0,3,1,1,1,3,1,3,1,3,0,3])[i.val]!)⟩
theorem forest_ok : forest.Check T := by decide +kernel
def away : State→List (Fin 3) := (fun i=>(#[[],[2],[1,2],[2,1,2],[1,2,1,2],[0],[2,0],[1,0],[2,1,0],[1,2,0],[2,1,2,0],[1,2,1,0],[2,1,2,1,0],[1,2,1,2,0],[1,2,1,2,1,0],[0,1,2],[2,0,1,2],[0,1,2,0],[2,0,1,2,0],[1,2,0,1,2],[2,1,2,0,1,2],[1,2,0,1,2,0],[2,1,2,0,1,2,0],[1,2,1,2,0,1,2],[2,1,2,1,2,0,1,2],[1,2,1,2,0,1,2,0],[2,1,2,1,2,0,1,2,0],[0,1,2,1,0],[2,0,1,2,1,0],[1,2,0,1,2,1,0],[2,1,2,0,1,2,1,0],[1,2,1,2,0,1,2,1,0],[2,1,2,1,2,0,1,2,1,0],[0,1,2,1,2],[0,1,2,0,1,2],[2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2],[0,1,2,1,2,0],[0,1,2,1,2,1,0],[0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0],[0,1,2,0,1,2,1,0],[2,0,1,2,0,1,2,1,0],[1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,1,0],[2,1,2,0,1,2,0,1,2,1,0],[1,2,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2,1,0],[0,1,2,1,2,0,1,2],[2,0,1,2,1,2,0,1,2],[0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,1,2,0,1,2],[2,1,2,0,1,2,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0],[2,0,1,2,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,1,2,0,1,2,0],[2,1,2,0,1,2,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,1,0],[2,0,1,2,1,2,0,1,2,1,0],[0,1,2,0,1,2,0,1,2,1,0],[2,0,1,2,0,1,2,0,1,2,1,0],[1,2,0,1,2,1,2,0,1,2,1,0],[2,1,2,0,1,2,1,2,0,1,2,1,0],[1,2,0,1,2,0,1,2,0,1,2,1,0],[2,1,2,0,1,2,0,1,2,0,1,2,1,0],[1,2,1,2,0,1,2,1,2,0,1,2,1,0],[1,2,1,2,0,1,2,0,1,2,0,1,2,1,0],[0,1,2,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2,1,0],[0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2,1,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,1,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,1,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,1,0],[1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,1,0],[0,1,2,1,2,0,1,2,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,1,2,0,1,2,1,0],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,1,0],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,1,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,1,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,1,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,1,0],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,1,0],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,1,0],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,1,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,1,0],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,1,0]])[i.val]!)
theorem routes : ∀ a,PathVertices.walkAway T a (away a)=0 := by decide +kernel
theorem conn : Connected archived := table_eq ▸ connected_of_routes (table_eq ▸ valid) 0 (fun a=>⟨_,routes a⟩)
def guard (a : State) := (0xa1:Nat).testBit a.val=true
instance (a : State) : Decidable (guard a) := by unfold guard;infer_instance
theorem stay : ∀ a r,guard a → r≠3 → guard (T.next a r) := by decide +kernel
def word : Fin 12→Nat := (fun i=>(#[0,32768,65536,524288,557056,589824,33554432,33587200,33619968,34078720,34111488,34144256])[i.val]!)
def flagged : Fin 12→Nat := (fun i=>(#[0x0,0x18000600000000000,0x6000001800000000000,0xc00000600000000000000,0xc00018600600000000000,0xc06000601800000000000,0x200000004000000000000000000000,0x200000004000018000600000000000,0x200000004006000001800000000000,0x200000004c00000600000000000000,0x200000004c00018600600000000000,0x200000004c06000601800000000000])[i.val]!)
def readout : Fin 12→Nat := (fun i=>(#[0x31031c71000031c408934e20008808934d34e20220228934d34e20220000224d3880031031000000c40c71031000000c40c71031000000c40c400008808934d34e28800224d38808934e20008808934d34e2022031c71031000000031c40000,0x31031c71000031c408934e20008808934d34e20220228934d34e21a22051e24d3880031031100002c40c71031340011f80ef1031000000c40c432c188fbd34e04e28800224d38808934e2000b4089e4d34e2022031c71031000000031c40000,0x31031c71000031c408934e20008808934d34e20220228934d34e22221871624d3880031031340011f80ef1031100002c40c71031000000c40c4b0cfbc18a04d34e28800224d3880b5e4e20008808934d34e2022031c71031000000031c40000,0x31031c71000031c4089352300088089369372902b0228935936250270000224dfb90332034000000c40c78036000000c40c7a03d48000ec40c400008808934d34e28892a24d38808934e20008808934d34e2022031c71031000000031c40000,0x31031c71000031c4089352300088089369372902b0228935936251a72051e24dfb90332034100002c40c78036340011f80efa03d48000ec40c432c188fbd34e04e28892a24d38808934e2000b4089e4d34e2022031c71031000000031c40000,0x31031c71000031c4089352300088089369372902b0228935936252271871624dfb90332034340011f80ef8036100002c40c7a03d48000ec40c4b0cfbc18a04d34e28892a24d3880b5e4e20008808934d34e2022031c71031000000031c40000,0x33039d7700003cfc09154e2000a80b1b4dd4e2022026a174d94e2022000030853880031031000000c40c71031000000c40c71031000000c40c400008808934d34e28800224d38808934e20008808934d34e2022031c71031000000031c40000,0x33039d7700003cfc09154e2000a80b1b4dd4e2022026a174d94e21a22051f0853880031031100002c40c71031340011f80ef1031000000c40c432c188fbd34e04e28800224d38808934e2000b4089e4d34e2022031c71031000000031c40000,0x33039d7700003cfc09154e2000a80b1b4dd4e2022026a174d94e2222187170853880031031340011f80ef1031100002c40c71031000000c40c4b0cfbc18a04d34e28800224d3880b5e4e20008808934d34e2022031c71031000000031c40000,0x33039d7700003cfc0915523000a80b1b69d72902b026a1759962502700003085fb90332034000000c40c78036000000c40c7a03d48000ec40c400008808934d34e28892a24d38808934e20008808934d34e2022031c71031000000031c40000,0x33039d7700003cfc0915523000a80b1b69d72902b026a175996251a72051f085fb90332034100002c40c78036340011f80efa03d48000ec40c432c188fbd34e04e28892a24d38808934e2000b4089e4d34e2022031c71031000000031c40000,0x33039d7700003cfc0915523000a80b1b69d72902b026a1759962522718717085fb90332034340011f80ef8036100002c40c7a03d48000ec40c4b0cfbc18a04d34e28892a24d3880b5e4e20008808934d34e2022031c71031000000031c40000])[i.val]!)
def mask (i : Fin 12) := (Fields.marks (flagged i) : State→Bool)
theorem clear : ∀ i a,guard a → mask i a=false := by decide +kernel
theorem sym : ∀ i,erasedSymmetric (V:=T) (mask i) := by unfold erasedSymmetric;decide +kernel
theorem bind (i) : literalMask (word i)=mask i := by
  funext a;change (word i).testBit (facetNumber archived a)=mask i a
  rw [table_eq,←forest.label_eq forest_ok a]
  exact (by decide +kernel : ∀ (j : Fin 12) a,(word j).testBit (forest.label a)=mask j a) i a
theorem check (i) : Packed.allBelow (Fields.allowed src dst 132 64 (flagged i) bits (readout i)) 132=true := by fin_cases i <;> decide +kernel
def transfer (i) : InternalMap T Combined.T (mask i) Combined.mask := dest_eq ▸ marks_eq ▸ Fields.internalMap src dst 132 64 (flagged i) bits (readout i) (check i)
theorem geometry (i) : Evidence archived 0 valid (literalMask (word i)) := by
  rw [bind i];let pk:=MixedBatch73M0S08.packets (12:Fin 190)
  have sm : erasedSymmetric (V:=archived) (mask i) := table_eq ▸ sym i
  have mover : InternalMap archived Combined.T (mask i) Combined.mask := table_eq ▸ transfer i
  refine (Combined.law.certify mover pk sm ?_ 0 (fun a=>⟨away a,table_eq ▸ routes a⟩)).toEvidence
  have fixedGuard : ∀ (a : State) (r : I4),guard a → r≠3 → guard (archived.next a r) := by rw [table_eq];exact stay
  intro z hz;apply seed_of_intact pk guard _ fixedGuard ((registered true archived 0 valid).rootLabel) (by decide +kernel : guard 0)
  intro a ha;cases e : z a with
  | false=>rfl
  | true=>exact Bool.noConfusion ((hz a e).symm.trans (clear i a ha))
theorem physical (i) : Small.Physical (fam (word i)) := ⟨_,_,(geometry i).physical,literal_family.symm⟩
theorem seed : Evidence archived 0 valid (literalMask 524288) := geometry 3
theorem achiral (w : Nat) (Y : Set (Set Point)) (h : Census.FullMaps (fam w) Y) : ProperMaps (fam w) Y :=
  no_split_at_fixed_edge 0 valid (literalMask w) 0 (conn 0 0) (by decide +kernel) (by decide +kernel) Y h
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.table_eq
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.bind
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.transfer
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.geometry
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.seed
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.physical
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.achiral
