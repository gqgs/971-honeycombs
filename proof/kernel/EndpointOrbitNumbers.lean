import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Bits

namespace SquareHex.EndpointOrbits
variable {n : Nat}
abbrev Edge (n : Nat) := Fin n × Fin n
def joinLabel (a b i : Fin n) := if i=a ∨ i=b then min a b else i

private theorem join_endpoints (a b : Fin n) : joinLabel a b a=joinLabel a b b := by simp [joinLabel]
private theorem join_le (a b i : Fin n) : joinLabel a b i≤i := by
  by_cases h : i=a ∨ i=b
  · rw [joinLabel,if_pos h];rcases h with rfl|rfl
    · exact min_le_left .. 
    · exact min_le_right ..
  · simp [joinLabel,h]

private theorem join_color {α : Type*} (f : Fin n→α) {a b : Fin n} (h : f a=f b) (i : Fin n) :
    f (joinLabel a b i)=f i := by
  by_cases hit : i=a ∨ i=b
  · rw [joinLabel,if_pos hit]
    rcases le_total a b with le|le
    · rw [min_eq_left le];rcases hit with rfl|rfl <;> first | rfl | exact h
    · rw [min_eq_right le];rcases hit with rfl|rfl <;> first | rfl | exact h.symm
  · simp [joinLabel,hit]

/-- Start at the singleton partition and merge the two incident classes at each edge.
The new name of a merged class is its smaller representative. -/
def labels : List (Edge n)→Vector (Fin n) n
  | []=>Vector.ofFn id
  | e::es=>
    let old:=labels es
    old.map (joinLabel old[e.1.val] old[e.2.val])

def key (es : List (Edge n)) (i : Fin n) := (labels es)[i.val]
@[simp] theorem key_nil (i : Fin n) : key [] i=i := by simp [key,labels]
theorem key_cons (e : Edge n) (es : List (Edge n)) (i : Fin n) :
    key (e::es) i=joinLabel (key es e.1) (key es e.2) (key es i) := by simp [key,labels]

theorem key_le (es : List (Edge n)) (i : Fin n) : key es i≤i := by
  induction es with
  | nil=>simp
  | cons e es ih=>rw [key_cons];exact le_trans (join_le ..) ih

theorem equal_on_edges (es : List (Edge n)) {a b} (e : (a,b)∈es) : key es a=key es b := by
  induction es with
  | nil=>simp at e
  | cons p es ih=>
    rw [List.mem_cons] at e
    simp only [key_cons]
    rcases e with h|h
    · subst p;exact join_endpoints .. 
    · rw [ih h]

/-- Every coloring constant on the given edges factors through these computed representatives. -/
theorem factor {α : Type*} (es : List (Edge n)) (f : Fin n→α)
    (ok : ∀ e∈es,f e.1=f e.2) (i : Fin n) : f (key es i)=f i := by
  induction es generalizing i with
  | nil=>simp
  | cons e es ih=>
    have tail := ih (fun j hj=>ok j (List.mem_cons_of_mem _ hj))
    rw [key_cons,join_color f ((tail e.1).trans ((ok e List.mem_cons_self).trans (tail e.2).symm)),tail]

theorem fixed (es : List (Edge n)) (i : Fin n) : key es (key es i)=key es i :=
  factor es (key es) (fun _ he=>equal_on_edges es he) i

abbrev Classes (es : List (Edge n)) := Quot (fun (a b : Fin n)=>(a,b)∈es)
abbrev Leaders (es : List (Edge n)) := {i : Fin n // key es i=i}

/-- The computed labels are exactly the edge-generated classes, with their least input index as representative. -/
def classEquiv (es : List (Edge n)) : Classes es ≃ Leaders es where
  toFun := Quot.lift (fun i=>⟨key es i,fixed es i⟩) (fun _ _ h=>Subtype.ext (equal_on_edges es h))
  invFun i := Quot.mk _ i.val
  left_inv := by
    intro q;induction q using Quot.ind with | _ i =>
      exact factor es (Quot.mk (fun a b=>(a,b)∈es)) (fun _ h=>Quot.sound h) i
  right_inv i := Subtype.ext i.property

def leaders (es : List (Edge n)) := (List.finRange n).filter (fun i=>decide (key es i=i))
theorem leader_mem (es : List (Edge n)) (i : Fin n) : key es i∈leaders es := by
  simp [leaders,fixed]

def number (es : List (Edge n)) (i : Fin n) := (leaders es).idxOf (key es i)

theorem same_number (es : List (Edge n)) (i j : Fin n) :
    number es i=number es j ↔ (Quot.mk _ i : Classes es)=Quot.mk _ j := by
  rw [show number es i=number es j ↔ key es i=key es j from List.idxOf_inj (leader_mem es i) (leader_mem es j)]
  constructor
  · intro h;apply (classEquiv es).injective;exact Subtype.ext h
  · intro h;exact congrArg (fun q=>((classEquiv es) q).val) h

def pack : List Bool→Nat
  | []=>0
  | b::bs=>Nat.bit b (pack bs)

theorem pack_at (bs : List Bool) {i : Nat} (h : i<bs.length) : (pack bs).testBit i=bs[i] := by
  induction bs generalizing i with
  | nil=>simp at h
  | cons b bs ih=>cases i with
    | zero=>simp [pack]
    | succ i=>simpa only [pack,Nat.testBit_bit_succ,List.getElem_cons_succ] using ih (i:=i) (by simpa using h)

def word (es : List (Edge n)) (f : Fin n→Bool) := pack ((leaders es).map f)

theorem word_at (es : List (Edge n)) (f : Fin n→Bool) (ok : ∀ e∈es,f e.1=f e.2) (i : Fin n) :
    (word es f).testBit (number es i)=f i := by
  have lt : number es i < (leaders es).length := List.idxOf_lt_length_iff.mpr (leader_mem es i)
  rw [word,pack_at _ (by simpa only [List.length_map] using lt),List.getElem_map]
  exact (congrArg f (List.getElem_idxOf lt)).trans (factor es f ok i)

end SquareHex.EndpointOrbits
#print axioms SquareHex.EndpointOrbits.classEquiv
#print axioms SquareHex.EndpointOrbits.same_number
#print axioms SquareHex.EndpointOrbits.word_at
