import NativeHeaderReader

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch
open Canonical.ConvexRegions.EndpointMarks SquareHex.EndpointOrbits
noncomputable section
set_option maxRecDepth 65536
variable {S U : Type*}

def Retains (T : Table S) (V : Table U) (f : S→U) : Prop :=
  (∀ a,T.tag a=V.tag (f a)) ∧ (∀ a (r : Fin 3),f (T.next a r.succ)=V.next (f a) r.succ)

def walk (T : Table S) (a : S) : List (Fin 3)→S
  | [] => a
  | r::w => walk T (T.next a r.succ) w

theorem walk_transport {T : Table S} {V : Table U} {f : S→U} (ok : Retains T V f)
    (a : S) (w) : f (walk T a w)=walk V (f a) w := by
  induction w generalizing a with
  | nil => rfl
  | cons r w ih => exact (ih (T.next a r.succ)).trans (congrArg (fun b=>walk V b w) (ok.2 a r))

inductive Test
  | color (path : List (Fin 3)) (tag : I4)
  | meet (left right : List (Fin 3))

def Test.run [DecidableEq S] (T : Table S) (a : S) : Test→Bool
  | .color w t => decide (T.tag (walk T a w)=t)
  | .meet p q => decide (walk T a p=walk T a q)

theorem Test.forward [DecidableEq S] [DecidableEq U] {T : Table S} {V : Table U} {f : S→U}
    (ok : Retains T V f) (a : S) (test : Test) (pass : test.run T a=true) : test.run V (f a)=true := by
  cases test with
  | color w t =>
    change decide (_ = _) = true at pass ⊢
    exact decide_eq_true ((congrArg V.tag (walk_transport ok a w)).symm.trans ((ok.1 _).symm.trans (of_decide_eq_true pass)))
  | meet p q =>
    change decide (_ = _) = true at pass ⊢
    exact decide_eq_true ((walk_transport ok a p).symm.trans ((congrArg f (of_decide_eq_true pass)).trans (walk_transport ok a q)))

theorem retained_unique [DecidableEq S] [DecidableEq U] {T : Table S} {V : Table U} {g : S→U}
    (agrees : Retains T V g) (root : S) (route : S→List (Fin 3))
    (spans : ∀ a,walk T root (route a)=a) (tests : List Test)
    (accept : tests.all (Test.run T root)=true)
    (reject : ∀ b,tests.all (Test.run V b)=true → b=g root)
    {f : S→U} (ok : Retains T V f) : f=g := by
  have atRoot : f root=g root := reject _ (List.all_eq_true.mpr (fun q hq=>
    q.forward ok root (List.all_eq_true.mp accept q hq)))
  funext a
  calc
    f a = f (walk T root (route a)) := congrArg f (spans a).symm
    _ = walk V (f root) (route a) := walk_transport ok _ _
    _ = walk V (g root) (route a) := congrArg (fun b=>walk V b (route a)) atRoot
    _ = g (walk T root (route a)) := (walk_transport agrees _ _).symm
    _ = g a := congrArg g (spans a)

def Preserves (T : Table S) (V : Table U) (f : S→U) : Prop :=
  (∀ a,T.tag a=V.tag (f a)) ∧ ∀ a r,f (T.next a r)=V.next (f a) r

theorem erased_step {n : Nat} (V : Table (Fin n)) (v : Nat) (a : Fin n) (r : I4) (hr : r≠2) :
    erased V v a=erased V v (V.next a r) := by
  apply congrArg (Nat.testBit v)
  apply (same_number _ _ _).2
  exact Quot.sound ((mem_facetEdges _ _ _).mpr ⟨r,hr,rfl⟩)

def pulledWord {n k : Nat} (T : Table (Fin n)) (V : Table (Fin k)) (v : Nat) (f : Fin n→Fin k) :=
  word (facetEdges T) (fun a=>erased V v (f a))

def pullReader {n k : Nat} {T : Table (Fin n)} {V : Table (Fin k)} {f : Fin n→Fin k}
    (ok : Preserves T V f) (v : Nat) :
    Reader T V (erased T (pulledWord T V v f)) (erased V v) := by
  refine ⟨f,fun a=>Prod.ext (ok.1 a) (word_at _ _ ?_ a),ok.2⟩
  rintro ⟨a,b⟩ he
  obtain ⟨r,hr,rfl⟩ := (mem_facetEdges _ _ _).mp he
  exact (erased_step V v (f a) r hr).trans (congrArg (erased V v) (ok.2 a r).symm)

def targetWord : Fin 2→Nat := ![8192,4]
theorem target_bits (k : Fin 2) : mark k=erased (table k) (targetWord k) := by fin_cases k <;> rfl

namespace Header
variable {n : Nat} (H : Header n)
theorem retained (s : H.Shared) (k) : Retains (H.source id) (fastRef k) H.read := by
  refine ⟨fun a=>(s k a).1,fun a r=>?_⟩
  fin_cases r
  · exact (s k a).2.2.2.1
  · exact (s k a).2.2.2.2.1
  · exact (s k a).2.2.2.2.2.1

def Compatible (z : Fin n→Fin n) (k : Fin 2) := ∀ a,H.read (z a)=H.zeroImage k a

theorem compatible_of_reader (s : H.Shared) {z k w}
    (unique : ∀ f,Retains (H.source id) (fastRef k) f → f=H.read)
    (R : Reader (H.source z) (table k) (erased (H.source z) w) (mark k)) :
    H.Compatible z k := by
  have rel : Retains (H.source id) (fastRef k) R.read := by
    rw [←fastRef_eq]
    refine ⟨fun a=>congrArg Prod.fst (R.obs a),fun a r=>?_⟩
    fin_cases r
    · exact R.step a 1
    · exact R.step a 2
    · exact R.step a 3
  have zz (a) : R.read (z a)=(fastRef k).next (R.read a) 0 :=
    (R.step a 0).trans (congrArg (fun T : Table (Fin 66)=>T.next (R.read a) 0) (fastRef_eq k))
  rw [unique _ rel] at zz
  exact fun a=>(zz a).trans (s k a).2.2.1.symm

theorem map_of_compatible (s : H.Shared) {z k} (c : H.Compatible z k) :
    Preserves (H.source z) (table k) H.read := by
  rw [fastRef_eq]
  refine ⟨fun a=>(s k a).1,fun a r=>?_⟩
  fin_cases r
  · exact (c a).trans (s k a).2.2.1
  · exact (s k a).2.2.2.1
  · exact (s k a).2.2.2.2.1
  · exact (s k a).2.2.2.2.2.1

theorem reader_iff (s : H.Shared) (z k)
    (unique : ∀ f,Retains (H.source id) (fastRef k) f → f=H.read) :
    (∃ w,Nonempty (Reader (H.source z) (table k) (erased (H.source z) w) (mark k))) ↔ H.Compatible z k := by
  constructor
  · rintro ⟨w,⟨R⟩⟩; exact H.compatible_of_reader s unique R
  · intro c
    refine ⟨pulledWord (H.source z) (table k) (targetWord k) H.read,?_⟩
    rw [target_bits]
    exact ⟨pullReader (H.map_of_compatible s c) _⟩
end Header
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.retained_unique
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.pullReader
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Header.reader_iff
