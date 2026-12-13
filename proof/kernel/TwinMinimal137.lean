import TwinSharedIndex
import E08Row12Census
import TwinCompleteBits
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.M137
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open Certificates
def selfBad (i : Fin 837) := (compareBits P137x137.C1.lhs P137x137.C1.rhs (R137.word i) (R137.word i)) || (compareBits P137x137.C2.lhs P137x137.C2.rhs (R137.word i) (R137.word i))
theorem noSelf : Packed.allBelow (fun i=>let x : Fin 837:=⟨i%837,Nat.mod_lt _ (by decide)⟩;!(fresh (key137 x)) || !selfBad x) 837=true := by decide +kernel
open private allBelow_spec from FrontierPackedReader
theorem separated (i) (newClass : fresh (key137 i)=true) : Function.Injective (behavior R137.archived (R137.literalMask (R137.word i))) := by
  apply minimal_of_root (s:=0) R137.valid R137.conn
  intro b eq;obtain ⟨ps,h⟩:=check_of_behavior eq
  change shortChecks R137.archived R137.archived (fun a=>(R137.word i).testBit (facetNumber R137.archived a)) (fun a=>(R137.word i).testBit (facetNumber R137.archived a)) 0 b ps at h
  rw [R137.table_eq] at h;simp only [←R137.forest.label_eq R137.forest_ok] at h
  have obs:=AtomicPhysical.observation h h.1 (P137x137.path b)
  have pick:=P137x137.fixed b
  cases k : P137x137.kind b with
  | none=>rw [k] at pick;exact False.elim (pick (congrArg Prod.fst (h.2 _ obs).1))
  | some g=>
    rw [k] at pick;rw [pick.1,pick.2] at obs
    have old:=allBelow_spec noSelf i.isLt
    simp [Nat.mod_eq_of_lt i.isLt,newClass,selfBad] at old
    fin_cases g
    · exact (by decide +kernel : ∀ x : Fin 132,P137x137.kind x=some 0 → 0=x) b k
    · have bits := (P137x137.C1.chart.exact (R137.word i) (R137.word i)).mp ⟨ps,obs,h.2⟩
      exact False.elim (Bool.noConfusion ((compareBits_complete (n:=75) bits).symm.trans old.1))
    · have bits := (P137x137.C2.chart.exact (R137.word i) (R137.word i)).mp ⟨ps,obs,h.2⟩
      exact False.elim (Bool.noConfusion ((compareBits_complete (n:=27) bits).symm.trans old.2))
def loopPath : Fin 132→List I4 := (fun i=>(#[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0,3],[0,3],[0,2,3,2],[0,3,2,3,2,3],[0,2,3,2],[0,3,2,3,2,3],[0,3,2,3,2,3],[0,2,3,2],[0,3,2,3,2,3],[0,2,3,2],[0,3],[0,3],[0,2],[0,3,2,3],[0,2],[0,3,2,3],[0,2,3,2,3,2],[1,2,3,2,1],[0,2,3,2,3,2],[0,2,3,2,3,2],[0,3,2,3],[0,2],[0,3,2,3],[0,2],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])[i.val]!)
theorem loops : ∀ b,stateWalk R12.T b (loopPath b)=b ∧ stateWalk R137.T 0 (loopPath b)≠0 := by decide +kernel
theorem notRow12 (i t) (hn : fresh (key137 i)=true) : ¬Census.FullMaps (R137.fam (R137.word i)) (R12.fam (R12.word t)) := by
  rintro ⟨g,hg⟩;let d:=R12.geometry t
  obtain ⟨b,ps,h⟩:=(R137.geometry i).toEvidence.forces_check (MixedBatch73M0S08.packets 137) (MixedBatch73M0S08.packets 12) d.sym d.walls d.intrinsic hg
  obtain ⟨p,ne⟩:=loops b
  have loop : stateWalk R12.archived b (loopPath b)=b := by rw [R12.table_eq];exact p
  have same : stateWalk R137.archived 0 (loopPath b)=0 := no_nontrivial_lift (separated i hn) (behavior_of_check h) (loopPath b) loop
  rw [R137.table_eq] at same;exact ne same
theorem tooSmall (i) (hn : fresh (key137 i)=true) {Y k} (d : LegacyView Y k) (bound : d.size<132) : ¬Census.FullMaps (R137.fam (R137.word i)) Y := by
  rintro ⟨g,hg⟩;obtain ⟨b,ps,h⟩:=(R137.geometry i).toEvidence.forces_check (MixedBatch73M0S08.packets 137) d.packet d.symmetric d.walls d.recover (hg.trans d.physicalEq)
  have le := min_size (separated i hn) R137.conn (behavior_of_check h)
  simp only [Fintype.card_fin] at le;omega
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.M137
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.M137.separated
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.M137.notRow12
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.M137.tooSmall
