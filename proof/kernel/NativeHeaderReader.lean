import OriginalNativeTwenty

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch
open SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536

structure Header (n : Nat) where
  tag : Fin n → I4
  m1 : Fin n → Fin n
  m2 : Fin n → Fin n
  m3 : Fin n → Fin n
  read : Fin n → Fin 66
  zeroImage : Fin 2 → Fin n → Fin 66
  marked : Fin 2 → Fin n → Bool

namespace Header
variable {n : Nat} (H : Header n)

def source (z : Fin n→Fin n) : Table (Fin n) :=
  ⟨H.tag, fun a r=>![z a,H.m1 a,H.m2 a,H.m3 a] r⟩

def Shared (H : Header n) : Prop := ∀ (k : Fin 2) (a : Fin n),
  H.tag a=(fastRef k).tag (H.read a) ∧ H.marked k a=fastMarks k (H.read a) ∧
  H.zeroImage k a=(fastRef k).next (H.read a) 0 ∧
  H.read (H.m1 a)=(fastRef k).next (H.read a) 1 ∧
  H.read (H.m2 a)=(fastRef k).next (H.read a) 2 ∧
  H.read (H.m3 a)=(fastRef k).next (H.read a) 3 ∧
  H.m1 (H.m1 a)=a ∧ H.m2 (H.m2 a)=a ∧ H.m3 (H.m3 a)=a
instance : Decidable H.Shared := by unfold Shared;infer_instance

def cand (k : Fin 2) (w : Nat) (z : Fin n→Fin n) (F : FacetForest n) (roots : List (Fin n)) :
    Candidate n := ⟨H.source z,w,k,H.read,F,roots⟩

def Local (k : Fin 2) (w : Nat) (z : Fin n→Fin n) (F : FacetForest n)
    (roots : List (Fin n)) (a : Fin n) : Prop :=
  let f := F.root a
  let b := z a
  f ≤ a ∧ F.root b=f ∧ F.root (H.m1 a)=f ∧ F.root (H.m3 a)=f ∧
  (f=a ∨ F.parent a≠2 ∧ F.height ((H.source z).next a (F.parent a))<F.height a) ∧
  w.testBit (roots.idxOf f)=H.marked k a ∧ H.read b=H.zeroImage k a ∧ z b=a

instance (k w z F roots a) : Decidable (H.Local k w z F roots a) := by unfold Local;infer_instance

theorem checked (s : H.Shared) (k w z F roots) (fixed : F.roots=roots)
    (all : (List.finRange n).all (fun a=>decide (H.Local k w z F roots a))=true) :
    (H.cand k w z F roots).Check := by
  have loc (a : Fin n) : H.Local k w z F roots a :=
    of_decide_eq_true (List.all_eq_true.mp all a (List.mem_finRange _))
  refine ⟨fun a=>⟨(loc a).1,?_,(loc a).2.2.2.2.1⟩,fixed,
    fun a=>(loc a).2.2.2.2.2.1.trans (s k a).2.1,fun a=>(s k a).1,?_,?_⟩
  · intro r hr
    fin_cases r
    · exact (loc a).2.1
    · exact (loc a).2.2.1
    · exact False.elim (hr rfl)
    · exact (loc a).2.2.2.1
  · intro a r
    fin_cases r
    · exact (loc a).2.2.2.2.2.2.1.trans (s k a).2.2.1
    · exact (s k a).2.2.2.1
    · exact (s k a).2.2.2.2.1
    · exact (s k a).2.2.2.2.2.1
  · intro a r
    fin_cases r
    · exact (loc a).2.2.2.2.2.2.2
    · exact (s k a).2.2.2.2.2.2.1
    · exact (s k a).2.2.2.2.2.2.2.1
    · exact (s k a).2.2.2.2.2.2.2.2
end Header
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.Header.checked
