import EndpointOrbitNumbers
import MixedBatch73M0S01Cols
import E01PackedBodies
namespace SquareHex.E01Mass.Centered.Seams.Packed.Numeric
open SquareHex.MixedMoves SquareHex.EndpointOrbits
variable {n : Nat}
def facetEdges (T : Table (Fin n)) : List (Edge n) :=
  (List.finRange n).flatMap (fun i=>[0,1,3].map (fun r=>(i,T.next i r)))

theorem mem_facetEdges (T : Table (Fin n)) (i j) :
    (i,j)∈facetEdges T ↔ ∃ r : I4,r≠2 ∧ T.next i r=j := by
  simp only [facetEdges,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]
  constructor
  · rintro ⟨a,r,hr,h⟩
    obtain rfl := congrArg Prod.fst h
    refine ⟨r,?_,congrArg Prod.snd h⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> decide
  · rintro ⟨r,ne,rfl⟩
    refine ⟨i,r,?_,rfl⟩
    fin_cases r <;> first | decide | contradiction

def facetNumber (T : Table (Fin n)) (i : Fin n) := number (facetEdges T) i
def erased (T : Table (Fin n)) (w : Nat) (i : Fin n) := w.testBit (facetNumber T i)

/-- Each flag records its least facet representative, a distance to it, and a rank pointing toward it. -/
structure FacetForest (n : Nat) where
  root : Fin n→Fin n
  height : Fin n→Nat
  parent : Fin n→I4

def FacetForest.Check (F : FacetForest n) (T : Table (Fin n)) : Prop := ∀ i : Fin n,
  (F.root i ≤ i) ∧ (∀ r : I4,r≠2 → F.root (T.next i r)=F.root i) ∧
  (F.root i=i ∨ (F.parent i≠2 ∧ F.height (T.next i (F.parent i))<F.height i))

instance (F : FacetForest n) (T : Table (Fin n)) : Decidable (F.Check T) := by unfold FacetForest.Check;infer_instance

def FacetForest.roots (F : FacetForest n) := (List.finRange n).filter (fun i=>decide (F.root i=i))
def FacetForest.label (F : FacetForest n) (i : Fin n) := F.roots.idxOf (F.root i)

theorem FacetForest.keys (F : FacetForest n) {T : Table (Fin n)} (ok : F.Check T) (i : Fin n) :
    key (facetEdges T) i=F.root i := by
  let es := facetEdges T
  have family : ∀ e∈es,F.root e.1=F.root e.2 := by
    rintro ⟨a,c⟩ he
    obtain ⟨r,hr,rfl⟩ := (mem_facetEdges T a c).mp he
    exact ((ok a).2.1 r hr).symm
  have same (i : Fin n) : key es i=key es (F.root i) := by
    generalize h : F.height i=k
    induction k using Nat.strong_induction_on generalizing i with
    | h k ih =>
      rcases (ok i).2.2 with fixed|⟨keep,less⟩
      · rw [fixed]
      · let j := T.next i (F.parent i)
        have down : F.height j<k := h ▸ less
        have hit : (i,j)∈es := (mem_facetEdges T i j).mpr ⟨_,keep,rfl⟩
        exact (equal_on_edges es hit).trans ((ih (F.height j) down j rfl).trans (congrArg (key es) ((ok i).2.1 _ keep)))
  apply le_antisymm
  · exact (same i).le.trans (key_le es _)
  · exact (factor es F.root family i).symm.le.trans (ok (key es i)).1

theorem FacetForest.roots_eq (F : FacetForest n) {T : Table (Fin n)} (ok : F.Check T) :
    leaders (facetEdges T)=F.roots := by
  simp only [leaders,FacetForest.roots,F.keys ok]

theorem FacetForest.label_eq (F : FacetForest n) {T : Table (Fin n)} (ok : F.Check T) (i : Fin n) :
    F.label i=facetNumber T i := by
  simp only [FacetForest.label,facetNumber,number,F.roots_eq ok,F.keys ok]


set_option maxRecDepth 65536
set_option maxHeartbeats 0
def batchIndex : Fin 14→Fin 8 := ![0,1,1,1,2,3,4,4,4,5,5,5,6,7]
def originalWord : Fin 14→Nat := ![0,0,8,256,0,0,0,8,1024,0,8,256,0,0]
abbrev batch (w : Fin 14) := MixedBatch73M0S01Cols.rows (batchIndex w)
private def forest0 : FacetForest 44 := ⟨fun a=>Fin.ofNat 44 ((fun i : Nat=>((0xaaa96582595e79966079e5d74196575d554e38925038e1c71092471c2084082000 : Nat) >>> (6*i)) % 64) a.val),
  fun a=>(fun i : Nat=>((0x4952644951126449512444 : Nat) >>> (2*i)) % 4) a.val,fun a=>Fin.ofNat 4 ((fun i : Nat=>((0xcd7374cd733374cd7334cc : Nat) >>> (2*i)) % 4) a.val)⟩
private theorem tab0 : batch 0=table 0 := by
  have h : ∀ a,(batch 0).tag a=(table 0).tag a := by decide +kernel
  have k : ∀ a r,(batch 0).next a r=(table 0).next a r := by decide +kernel
  exact (show ∀ (u v : Table (Fin 44)),u.tag=v.tag → u.next=v.next → u=v from by
    intro u v h k;cases u;cases v;congr) _ _ (funext h) (funext (fun a=>funext (k a)))
private theorem word0 : erased (batch 0) (originalWord 0)=mark 0 := by
  rw [tab0];funext i
  unfold erased
  rw [←(forest0).label_eq (by decide +kernel : (forest0).Check (table 0)) i]
  exact (by decide +kernel : ∀ a,(originalWord 0).testBit ((forest0).label a)=mark 0 a) i
private def forest1 : FacetForest 44 := ⟨fun a=>Fin.ofNat 44 ((fun i : Nat=>((0xaaa96582595e78926079e38e40924e39554e38925038e1c71092471c2084082000 : Nat) >>> (6*i)) % 64) a.val),
  fun a=>(fun i : Nat=>((0x2112422e021c29a642288211241088208 : Nat) >>> (3*i)) % 8) a.val,fun a=>Fin.ofNat 4 ((fun i : Nat=>((0xcd735cc74cc374cd7334cc : Nat) >>> (2*i)) % 4) a.val)⟩
private theorem tab1 : batch 1=table 1 := by
  have h : ∀ a,(batch 1).tag a=(table 1).tag a := by decide +kernel
  have k : ∀ a r,(batch 1).next a r=(table 1).next a r := by decide +kernel
  exact (show ∀ (u v : Table (Fin 44)),u.tag=v.tag → u.next=v.next → u=v from by
    intro u v h k;cases u;cases v;congr) _ _ (funext h) (funext (fun a=>funext (k a)))
private theorem word1 : erased (batch 1) (originalWord 1)=mark 1 := by
  rw [tab1];funext i
  unfold erased
  rw [←(forest1).label_eq (by decide +kernel : (forest1).Check (table 1)) i]
  exact (by decide +kernel : ∀ a,(originalWord 1).testBit ((forest1).label a)=mark 1 a) i
private def forest2 : FacetForest 44 := ⟨fun a=>Fin.ofNat 44 ((fun i : Nat=>((0xaaa96582595e78926079e38e40924e39554e38925038e1c71092471c2084082000 : Nat) >>> (6*i)) % 64) a.val),
  fun a=>(fun i : Nat=>((0x2112422e021c29a642288211241088208 : Nat) >>> (3*i)) % 8) a.val,fun a=>Fin.ofNat 4 ((fun i : Nat=>((0xcd735cc74cc374cd7334cc : Nat) >>> (2*i)) % 4) a.val)⟩
private theorem tab2 : batch 2=table 2 := by
  have h : ∀ a,(batch 2).tag a=(table 2).tag a := by decide +kernel
  have k : ∀ a r,(batch 2).next a r=(table 2).next a r := by decide +kernel
  exact (show ∀ (u v : Table (Fin 44)),u.tag=v.tag → u.next=v.next → u=v from by
    intro u v h k;cases u;cases v;congr) _ _ (funext h) (funext (fun a=>funext (k a)))
private theorem word2 : erased (batch 2) (originalWord 2)=mark 2 := by
  rw [tab2];funext i
  unfold erased
  rw [←(forest2).label_eq (by decide +kernel : (forest2).Check (table 2)) i]
  exact (by decide +kernel : ∀ a,(originalWord 2).testBit ((forest2).label a)=mark 2 a) i
private def forest3 : FacetForest 44 := ⟨fun a=>Fin.ofNat 44 ((fun i : Nat=>((0xaaa96582595e78926079e38e40924e39554e38925038e1c71092471c2084082000 : Nat) >>> (6*i)) % 64) a.val),
  fun a=>(fun i : Nat=>((0x2112422e021c29a642288211241088208 : Nat) >>> (3*i)) % 8) a.val,fun a=>Fin.ofNat 4 ((fun i : Nat=>((0xcd735cc74cc374cd7334cc : Nat) >>> (2*i)) % 4) a.val)⟩
private theorem tab3 : batch 3=table 3 := by
  have h : ∀ a,(batch 3).tag a=(table 3).tag a := by decide +kernel
  have k : ∀ a r,(batch 3).next a r=(table 3).next a r := by decide +kernel
  exact (show ∀ (u v : Table (Fin 44)),u.tag=v.tag → u.next=v.next → u=v from by
    intro u v h k;cases u;cases v;congr) _ _ (funext h) (funext (fun a=>funext (k a)))
private theorem word3 : erased (batch 3) (originalWord 3)=mark 3 := by
  rw [tab3];funext i
  unfold erased
  rw [←(forest3).label_eq (by decide +kernel : (forest3).Check (table 3)) i]
  exact (by decide +kernel : ∀ a,(originalWord 3).testBit ((forest3).label a)=mark 3 a) i
private def forest4 : FacetForest 44 := ⟨fun a=>Fin.ofNat 44 ((fun i : Nat=>((0xaaa0821020871c92441c738e40924e39554e38925038e1c71092471c2084082000 : Nat) >>> (6*i)) % 64) a.val),
  fun a=>(fun i : Nat=>((0x21c6994524ca29a642288211241088208 : Nat) >>> (3*i)) % 8) a.val,fun a=>Fin.ofNat 4 ((fun i : Nat=>((0xc74ccc731df374cd7334cc : Nat) >>> (2*i)) % 4) a.val)⟩
private theorem tab4 : batch 4=table 4 := by
  have h : ∀ a,(batch 4).tag a=(table 4).tag a := by decide +kernel
  have k : ∀ a r,(batch 4).next a r=(table 4).next a r := by decide +kernel
  exact (show ∀ (u v : Table (Fin 44)),u.tag=v.tag → u.next=v.next → u=v from by
    intro u v h k;cases u;cases v;congr) _ _ (funext h) (funext (fun a=>funext (k a)))
private theorem word4 : erased (batch 4) (originalWord 4)=mark 4 := by
  rw [tab4];funext i
  unfold erased
  rw [←(forest4).label_eq (by decide +kernel : (forest4).Check (table 4)) i]
  exact (by decide +kernel : ∀ a,(originalWord 4).testBit ((forest4).label a)=mark 4 a) i
private def forest5 : FacetForest 44 := ⟨fun a=>Fin.ofNat 44 ((fun i : Nat=>((0xaaa0821020871c92441c738e40924e39554e38925038e1c71092471c2084082000 : Nat) >>> (6*i)) % 64) a.val),
  fun a=>(fun i : Nat=>((0x21c6994524ca29a642288211241088208 : Nat) >>> (3*i)) % 8) a.val,fun a=>Fin.ofNat 4 ((fun i : Nat=>((0xc74ccc731dc374cd7334cc : Nat) >>> (2*i)) % 4) a.val)⟩
private theorem tab5 : batch 5=table 5 := by
  have h : ∀ a,(batch 5).tag a=(table 5).tag a := by decide +kernel
  have k : ∀ a r,(batch 5).next a r=(table 5).next a r := by decide +kernel
  exact (show ∀ (u v : Table (Fin 44)),u.tag=v.tag → u.next=v.next → u=v from by
    intro u v h k;cases u;cases v;congr) _ _ (funext h) (funext (fun a=>funext (k a)))
private theorem word5 : erased (batch 5) (originalWord 5)=mark 5 := by
  rw [tab5];funext i
  unfold erased
  rw [←(forest5).label_eq (by decide +kernel : (forest5).Check (table 5)) i]
  exact (by decide +kernel : ∀ a,(originalWord 5).testBit ((forest5).label a)=mark 5 a) i
private def forest6 : FacetForest 44 := ⟨fun a=>Fin.ofNat 44 ((fun i : Nat=>((0x422085ef6724f7af786737bd6ae72530738e7225273884410800 : Nat) >>> (5*i)) % 32) a.val),
  fun a=>(fun i : Nat=>((0x666e664951126449512444 : Nat) >>> (2*i)) % 4) a.val,fun a=>Fin.ofNat 4 ((fun i : Nat=>((0x331f75cd733374cd7334cc : Nat) >>> (2*i)) % 4) a.val)⟩
private theorem tab6 : batch 6=table 6 := by
  have h : ∀ a,(batch 6).tag a=(table 6).tag a := by decide +kernel
  have k : ∀ a r,(batch 6).next a r=(table 6).next a r := by decide +kernel
  exact (show ∀ (u v : Table (Fin 44)),u.tag=v.tag → u.next=v.next → u=v from by
    intro u v h k;cases u;cases v;congr) _ _ (funext h) (funext (fun a=>funext (k a)))
private theorem word6 : erased (batch 6) (originalWord 6)=mark 6 := by
  rw [tab6];funext i
  unfold erased
  rw [←(forest6).label_eq (by decide +kernel : (forest6).Check (table 6)) i]
  exact (by decide +kernel : ∀ a,(originalWord 6).testBit ((forest6).label a)=mark 6 a) i
private def forest7 : FacetForest 44 := ⟨fun a=>Fin.ofNat 44 ((fun i : Nat=>((0x422085ef6724f7af786737bd6ae72530738e7225273884410800 : Nat) >>> (5*i)) % 32) a.val),
  fun a=>(fun i : Nat=>((0x666e664951126449512444 : Nat) >>> (2*i)) % 4) a.val,fun a=>Fin.ofNat 4 ((fun i : Nat=>((0x331f75cd733374cd7334cc : Nat) >>> (2*i)) % 4) a.val)⟩
private theorem tab7 : batch 7=table 7 := by
  have h : ∀ a,(batch 7).tag a=(table 7).tag a := by decide +kernel
  have k : ∀ a r,(batch 7).next a r=(table 7).next a r := by decide +kernel
  exact (show ∀ (u v : Table (Fin 44)),u.tag=v.tag → u.next=v.next → u=v from by
    intro u v h k;cases u;cases v;congr) _ _ (funext h) (funext (fun a=>funext (k a)))
private theorem word7 : erased (batch 7) (originalWord 7)=mark 7 := by
  rw [tab7];funext i
  unfold erased
  rw [←(forest7).label_eq (by decide +kernel : (forest7).Check (table 7)) i]
  exact (by decide +kernel : ∀ a,(originalWord 7).testBit ((forest7).label a)=mark 7 a) i
private def forest8 : FacetForest 44 := ⟨fun a=>Fin.ofNat 44 ((fun i : Nat=>((0x422085ef6724f7af786737bd6ae72530738e7225273884410800 : Nat) >>> (5*i)) % 32) a.val),
  fun a=>(fun i : Nat=>((0x666e664951126449512444 : Nat) >>> (2*i)) % 4) a.val,fun a=>Fin.ofNat 4 ((fun i : Nat=>((0x331f75cd733374cd7334cc : Nat) >>> (2*i)) % 4) a.val)⟩
private theorem tab8 : batch 8=table 8 := by
  have h : ∀ a,(batch 8).tag a=(table 8).tag a := by decide +kernel
  have k : ∀ a r,(batch 8).next a r=(table 8).next a r := by decide +kernel
  exact (show ∀ (u v : Table (Fin 44)),u.tag=v.tag → u.next=v.next → u=v from by
    intro u v h k;cases u;cases v;congr) _ _ (funext h) (funext (fun a=>funext (k a)))
private theorem word8 : erased (batch 8) (originalWord 8)=mark 8 := by
  rw [tab8];funext i
  unfold erased
  rw [←(forest8).label_eq (by decide +kernel : (forest8).Check (table 8)) i]
  exact (by decide +kernel : ∀ a,(originalWord 8).testBit ((forest8).label a)=mark 8 a) i
private def forest9 : FacetForest 44 := ⟨fun a=>Fin.ofNat 44 ((fun i : Nat=>((0x422085ef2524f79ce8252e756ae72530738e7225273884410800 : Nat) >>> (5*i)) % 32) a.val),
  fun a=>(fun i : Nat=>((0x28a29a2e221c29a642288211241088208 : Nat) >>> (3*i)) % 8) a.val,fun a=>Fin.ofNat 4 ((fun i : Nat=>((0x331f5dc74cc374cd7334cc : Nat) >>> (2*i)) % 4) a.val)⟩
private theorem tab9 : batch 9=table 9 := by
  have h : ∀ a,(batch 9).tag a=(table 9).tag a := by decide +kernel
  have k : ∀ a r,(batch 9).next a r=(table 9).next a r := by decide +kernel
  exact (show ∀ (u v : Table (Fin 44)),u.tag=v.tag → u.next=v.next → u=v from by
    intro u v h k;cases u;cases v;congr) _ _ (funext h) (funext (fun a=>funext (k a)))
private theorem word9 : erased (batch 9) (originalWord 9)=mark 9 := by
  rw [tab9];funext i
  unfold erased
  rw [←(forest9).label_eq (by decide +kernel : (forest9).Check (table 9)) i]
  exact (by decide +kernel : ∀ a,(originalWord 9).testBit ((forest9).label a)=mark 9 a) i
private def forest10 : FacetForest 44 := ⟨fun a=>Fin.ofNat 44 ((fun i : Nat=>((0x422085ef2524f79ce8252e756ae72530738e7225273884410800 : Nat) >>> (5*i)) % 32) a.val),
  fun a=>(fun i : Nat=>((0x28a29a2e221c29a642288211241088208 : Nat) >>> (3*i)) % 8) a.val,fun a=>Fin.ofNat 4 ((fun i : Nat=>((0x331f5dc74cc374cd7334cc : Nat) >>> (2*i)) % 4) a.val)⟩
private theorem tab10 : batch 10=table 10 := by
  have h : ∀ a,(batch 10).tag a=(table 10).tag a := by decide +kernel
  have k : ∀ a r,(batch 10).next a r=(table 10).next a r := by decide +kernel
  exact (show ∀ (u v : Table (Fin 44)),u.tag=v.tag → u.next=v.next → u=v from by
    intro u v h k;cases u;cases v;congr) _ _ (funext h) (funext (fun a=>funext (k a)))
private theorem word10 : erased (batch 10) (originalWord 10)=mark 10 := by
  rw [tab10];funext i
  unfold erased
  rw [←(forest10).label_eq (by decide +kernel : (forest10).Check (table 10)) i]
  exact (by decide +kernel : ∀ a,(originalWord 10).testBit ((forest10).label a)=mark 10 a) i
private def forest11 : FacetForest 44 := ⟨fun a=>Fin.ofNat 44 ((fun i : Nat=>((0x422085ef2524f79ce8252e756ae72530738e7225273884410800 : Nat) >>> (5*i)) % 32) a.val),
  fun a=>(fun i : Nat=>((0x28a29a2e221c29a642288211241088208 : Nat) >>> (3*i)) % 8) a.val,fun a=>Fin.ofNat 4 ((fun i : Nat=>((0x331f5dc74cc374cd7334cc : Nat) >>> (2*i)) % 4) a.val)⟩
private theorem tab11 : batch 11=table 11 := by
  have h : ∀ a,(batch 11).tag a=(table 11).tag a := by decide +kernel
  have k : ∀ a r,(batch 11).next a r=(table 11).next a r := by decide +kernel
  exact (show ∀ (u v : Table (Fin 44)),u.tag=v.tag → u.next=v.next → u=v from by
    intro u v h k;cases u;cases v;congr) _ _ (funext h) (funext (fun a=>funext (k a)))
private theorem word11 : erased (batch 11) (originalWord 11)=mark 11 := by
  rw [tab11];funext i
  unfold erased
  rw [←(forest11).label_eq (by decide +kernel : (forest11).Check (table 11)) i]
  exact (by decide +kernel : ∀ a,(originalWord 11).testBit ((forest11).label a)=mark 11 a) i
private def forest12 : FacetForest 44 := ⟨fun a=>Fin.ofNat 44 ((fun i : Nat=>((0x42208473a52439dce8252e756ae72530738e7225273884410800 : Nat) >>> (5*i)) % 32) a.val),
  fun a=>(fun i : Nat=>((0x666d9ab66ed26449512444 : Nat) >>> (2*i)) % 4) a.val,fun a=>Fin.ofNat 4 ((fun i : Nat=>((0x331ccd731df374cd7334cc : Nat) >>> (2*i)) % 4) a.val)⟩
private theorem tab12 : batch 12=table 12 := by
  have h : ∀ a,(batch 12).tag a=(table 12).tag a := by decide +kernel
  have k : ∀ a r,(batch 12).next a r=(table 12).next a r := by decide +kernel
  exact (show ∀ (u v : Table (Fin 44)),u.tag=v.tag → u.next=v.next → u=v from by
    intro u v h k;cases u;cases v;congr) _ _ (funext h) (funext (fun a=>funext (k a)))
private theorem word12 : erased (batch 12) (originalWord 12)=mark 12 := by
  rw [tab12];funext i
  unfold erased
  rw [←(forest12).label_eq (by decide +kernel : (forest12).Check (table 12)) i]
  exact (by decide +kernel : ∀ a,(originalWord 12).testBit ((forest12).label a)=mark 12 a) i
private def forest13 : FacetForest 44 := ⟨fun a=>Fin.ofNat 44 ((fun i : Nat=>((0x42208473a52439dce8252e756ae72530738e7225273884410800 : Nat) >>> (5*i)) % 32) a.val),
  fun a=>(fun i : Nat=>((0x666d9ab66ed26449512444 : Nat) >>> (2*i)) % 4) a.val,fun a=>Fin.ofNat 4 ((fun i : Nat=>((0x331ccd731dc374cd7334cc : Nat) >>> (2*i)) % 4) a.val)⟩
private theorem tab13 : batch 13=table 13 := by
  have h : ∀ a,(batch 13).tag a=(table 13).tag a := by decide +kernel
  have k : ∀ a r,(batch 13).next a r=(table 13).next a r := by decide +kernel
  exact (show ∀ (u v : Table (Fin 44)),u.tag=v.tag → u.next=v.next → u=v from by
    intro u v h k;cases u;cases v;congr) _ _ (funext h) (funext (fun a=>funext (k a)))
private theorem word13 : erased (batch 13) (originalWord 13)=mark 13 := by
  rw [tab13];funext i
  unfold erased
  rw [←(forest13).label_eq (by decide +kernel : (forest13).Check (table 13)) i]
  exact (by decide +kernel : ∀ a,(originalWord 13).testBit ((forest13).label a)=mark 13 a) i
theorem actual_table (w : Fin 14) : batch w=table w := by
  fin_cases w
  · exact tab0
  · exact tab1
  · exact tab2
  · exact tab3
  · exact tab4
  · exact tab5
  · exact tab6
  · exact tab7
  · exact tab8
  · exact tab9
  · exact tab10
  · exact tab11
  · exact tab12
  · exact tab13
theorem actual_erasure (w : Fin 14) : erased (batch w) (originalWord w)=mark w := by
  fin_cases w
  · exact word0
  · exact word1
  · exact word2
  · exact word3
  · exact word4
  · exact word5
  · exact word6
  · exact word7
  · exact word8
  · exact word9
  · exact word10
  · exact word11
  · exact word12
  · exact word13
open Set Census.Geometry SquareHex.MixedMoves.Marked
/-- E01.bodiesAt, expanded to its original batch, word, least-flag facet
number and union of closed developed flag tetrahedra. -/
theorem original_batch_region (w : Fin 14) (ok : Valid true (batch w))
    (x : FlagLabel (batch w) 0 ok) :
    flat '' groupedBody (erased (batch w) (originalWord w)) x=
      flat '' ((representation.motion x.val.2).toEquiv '' reachedUnion w x.val.1) :=
  region_of_binding ok (actual_table w) (actual_erasure w) x
end SquareHex.E01Mass.Centered.Seams.Packed.Numeric
#print axioms SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table
#print axioms SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_erasure
#print axioms SquareHex.E01Mass.Centered.Seams.Packed.Numeric.original_batch_region
