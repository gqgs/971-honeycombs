import SevenH7R1
import SevenMaterialChecks
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.X05
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H7R1
def mask (a : Fin 88) := (0xc00000c000c030000:Nat).testBit a.val
theorem bind : ConvexRegions.EndpointMarks.erased archived 8224=mask := by
  funext a;change erased archived 8224 a=mask a;rw [table_eq];unfold erased
  rw [←forest.label_eq forest_ok a]
  exact (by decide +kernel : ∀ a,Nat.testBit 8224 (forest.label a)=mask a) a
def read : Fin 88→Material.L := (fun i=>(#[0,0,0,0,0,25,0,28,25,28,0,19,0,23,13,13,18,17,19,1,22,3,19,23,13,13,18,17,19,0,22,0,0,0,25,2,25,0,4,10,0,29,12,30,27,5,27,0,6,8,0,26,7,26,0,0,0,21,0,20,15,13,14,13,19,19,11,24,9,20,16,13,14,13,19,0,19,0,25,25,25,0,25,0,0,0,0,0])[i.val]!)
theorem tags : ∀ a,T.tag a=Material.T.tag (read a) := by decide +kernel
theorem bits : ∀ a,mask a=Material.mask (read a) := by decide +kernel
theorem steps : ∀ a r,r≠3 ∨ mask a=true → read (T.next a r)=Material.T.next (read a) r := by decide +kernel
theorem sym : erasedSymmetric (V:=T) mask := by unfold erasedSymmetric;decide +kernel
def intact (a : Fin 88) := (0x5:Nat).testBit a.val=true
instance (a : Fin 88) : Decidable (intact a) := by unfold intact;infer_instance
theorem off : ∀ a,intact a → mask a=false := by decide +kernel
theorem stay : ∀ a r,intact a → r≠3 → intact (T.next a r) := by decide +kernel
theorem geometry : Evidence T 0 packetValid mask := by
  let x:=(registered true T 0 packetValid).rootLabel
  have hx : intact x.val.1 := (by decide +kernel : intact 0)
  exact evidence_of_cloud pk Material.arithmetic (fun _ _=>rfl)
    (pull_closure read tags bits steps Material.closure) (pull_section read tags bits Material.sections)
    (pull_spheres read tags Material.spheres) sym (seed_of_intact pk intact off stay x hx) 0 (fun a=>⟨_,routes a⟩)
def probe : Probe := .ask [3,2,1,3,2,3,2,1,3,2,3,2] 0 true (.ask [1,3,2,1,3,2] 1 true (.leaf true) (.leaf false)) (.leaf false)
def model : Model := ⟨_,0,T,mask,packetValid,pk,geometry,probe,by decide +kernel⟩
theorem archive_family : model.family=groupFamily archived 0 (MixedBatch73M0S07W1N2Cols.firstRanks 0).1 (ConvexRegions.EndpointMarks.erased archived 8224) := by
  rw [bind]
  have same {A B : Table (Fin 88)} (v : Valid true A) (u : Valid true B) (e : A=B) : groupFamily A 0 v mask=groupFamily B 0 u mask := by subst B;rfl
  exact same packetValid _ table_eq.symm
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.X05
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.X05.bind
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.X05.geometry
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.X05.archive_family
