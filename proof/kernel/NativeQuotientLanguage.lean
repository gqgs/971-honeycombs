import NativeFlagLanguageComparison
import FrontierPackedReader
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch Internal
open private allBelow_spec from FrontierPackedReader
noncomputable section
theorem eval_reader {S U : Type} [Fintype S] [Fintype U] {T : Table S} {V : Table U} {m n}
    (R : Reader T V m n) (onto : Function.Surjective R.read) (q : FlagTree) : q.eval T m=q.eval V n := by
  let I : Reader V V n n := ⟨id,fun _=>rfl,fun _ _=>rfl⟩
  have obs (p : Probe) (a : S) : p.run T m a=p.run V n (R.read a) := by
    obtain ⟨ps,h⟩:=E01.ReaderFamilies.short_of_readers R I (s:=a) (u:=R.read a) rfl
    exact p.invariant h
  have occ (p : Probe) : Occurs p T m ↔ Occurs p V n := by
    constructor
    · rintro ⟨a,h⟩;exact ⟨_,(obs p a).symm.trans h⟩
    · rintro ⟨u,h⟩;obtain ⟨a,rfl⟩:=onto u;exact ⟨a,(obs p a).trans h⟩
  induction q with
  | leaf=>rfl
  | ask p y n hy hn=>simp only [FlagTree.eval,occ p,hy,hn]

structure Language where
  size : Nat
  pos : 0<size
  raw : Packed.Codes
  marks : Nat
namespace Language
instance (l : Language) : NeZero l.size := ⟨Nat.ne_of_gt l.pos⟩
abbrev T (l : Language) := l.raw.table l.size
abbrev mask (l : Language) (a : Fin l.size) := l.marks.testBit a.val
end Language

def fullAt (src : Packed.Codes) (sn : Nat) (dst : Language) (facet word z i : Nat) :=
  let read a:=Packed.digit z a % dst.size
  let edge x y:=read (Packed.digit x i % sn)==Packed.digit y (read i) % dst.size
  (Packed.digit src.tags i % 4 == Packed.digit dst.raw.tags (read i) % 4) &&
  (word.testBit (Packed.digit facet i)==dst.marks.testBit (read i)) &&
  edge src.r0 dst.raw.r0 && edge src.r1 dst.raw.r1 && edge src.r2 dst.raw.r2 && edge src.r3 dst.raw.r3

def readFull (src : Packed.Codes) (sn : Nat) [NeZero sn] (dst : Language) (facet word z : Nat)
    (h : Packed.allBelow (fullAt src sn dst facet word z) sn=true) :
    Reader (src.table sn) dst.T (fun a=>word.testBit (Packed.digit facet a.val)) dst.mask := by
  let f (a : Fin sn) : Fin dst.size := ⟨Packed.digit z a.val % dst.size,Nat.mod_lt _ dst.pos⟩
  have field (a : Fin sn) := allBelow_spec h a.isLt
  simp only [fullAt,Bool.and_eq_true,beq_iff_eq] at field
  refine ⟨f,?_,?_⟩
  · intro a;exact Prod.ext (Fin.ext (field a).1.1.1.1.1) (field a).1.1.1.1.2
  · intro a r;apply Fin.ext;fin_cases r
    · exact (field a).1.1.1.2
    · exact (field a).1.1.2
    · exact (field a).1.2
    · exact (field a).2

theorem connected_of_parents {S : Type} (T : Table S) (base : S) (height : S→Nat) (via : S→I4)
    (back : ∀ a r,T.next (T.next a r) r=a)
    (descent : ∀ a,a=base ∨ height (T.next a (via a))<height a) : Connected T := by
  have append (a : S) (p q : List I4) : stateWalk T a (p++q)=stateWalk T (stateWalk T a p) q := by
    induction p generalizing a with
    | nil=>rfl
    | cons r p ih=>exact ih _
  have paths (a : S) : (∃ p,stateWalk T a p=base) ∧ (∃ q,stateWalk T base q=a) := by
    generalize e : height a=k
    induction k using Nat.strong_induction_on generalizing a with
    | h k ih=>
      rcases descent a with rfl|h
      · exact ⟨⟨[],rfl⟩,⟨[],rfl⟩⟩
      · obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩:=ih _ (h.trans_le e.le) (T.next a (via a)) rfl
        refine ⟨⟨via a::p,hp⟩,⟨q++[via a],?_⟩⟩
        rw [append,hq];exact back _ _
  intro a b;obtain ⟨p,hp⟩:=(paths a).1;obtain ⟨q,hq⟩:=(paths b).2
  exact ⟨p++q,(append ..).trans (hp ▸ hq)⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.eval_reader
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.readFull
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.connected_of_parents
