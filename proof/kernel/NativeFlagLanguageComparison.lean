import FrontierRowRegistration
import NativeIntegerObserver
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch Internal
noncomputable section
def Connected {S : Type} (T : Table S) := ∀ a b,∃ w,stateWalk T a w=b

private theorem walk_append {S} (T : Table S) (a : S) (p q : List I4) :
    stateWalk T a (p++q)=stateWalk T (stateWalk T a p) q := by
  induction p generalizing a with
  | nil=>rfl
  | cons r p ih=>exact ih _

private theorem walk_reverse {S} {T : Table S} (v : Valid true T) (a : S) (w : List I4) :
    stateWalk T (stateWalk T a w) w.reverse=a := by
  induction w generalizing a with
  | nil=>rfl
  | cons r w ih=>
    change stateWalk T (stateWalk T (T.next a r) w) (r::w).reverse=a
    rw [List.reverse_cons,walk_append,ih];exact (v a r).1

theorem connected_of_routes {S} {T : Table S} (v : Valid true T) (s : S)
    (p : ∀ a,∃ w,PathVertices.walkAway T a w=s) : Connected T := by
  have lift (a : S) (w : List (Fin 3)) : stateWalk T a (w.map Fin.succ)=PathVertices.walkAway T a w := by
    induction w generalizing a with
    | nil=>rfl
    | cons r w ih=>exact ih _
  intro a b;obtain ⟨x,hx⟩:=p a;obtain ⟨y,hy⟩:=p b
  refine ⟨x.map Fin.succ++(y.map Fin.succ).reverse,?_⟩
  rw [walk_append,lift,hx,←hy,←lift,walk_reverse v]

abbrev Occurs {S : Type} (p : Probe) (T : Table S) (m : S→Bool) := ∃ a,p.run T m a=true

theorem occurs_iff {S U : Type} {T : Table S} {V : Table U} {m n} {a u ps}
    (h : shortChecks T V m n a u ps) (s : Connected T) (t : Connected V) (p : Probe) :
    Occurs p T m ↔ Occurs p V n := by
  have walk (w : List I4) : p.run T m (stateWalk T a w)=p.run V n (stateWalk V u w) :=
    p.invariant ⟨AtomicPhysical.observation h h.1 w,h.2⟩
  constructor
  · rintro ⟨b,hb⟩;obtain ⟨w,hw⟩:=s a b;exact ⟨_,(walk w).symm.trans (hw ▸ hb)⟩
  · rintro ⟨b,hb⟩;obtain ⟨w,hw⟩:=t u b;exact ⟨_,(walk w).trans (hw ▸ hb)⟩

inductive FlagTree where
  | leaf (id : Nat)
  | ask (p : Probe) (yes no : FlagTree)
def FlagTree.eval {S : Type} [Fintype S] (q : FlagTree) (T : Table S) (m : S→Bool) : Nat :=
  match q with
  | .leaf k=>k
  | .ask p y n=>if Occurs p T m then y.eval T m else n.eval T m

theorem FlagTree.invariant {S U : Type} [Fintype S] [Fintype U] {T : Table S} {V : Table U}
    {m n} {a u ps} (h : shortChecks T V m n a u ps) (s : Connected T) (t : Connected V) (q : FlagTree) :
    q.eval T m=q.eval V n := by
  induction q with
  | leaf=>rfl
  | ask p y n hy hn=>simp only [FlagTree.eval,occurs_iff h s t p,hy,hn]

private theorem reads_walk {S U : Type} {T : Table S} {V : Table U} {m n} (R : Reader T V m n)
    (a : S) (w : List I4) : R.read (stateWalk T a w)=stateWalk V (R.read a) w := by
  induction w generalizing a with
  | nil=>rfl
  | cons r w ih=>
    change R.read (stateWalk T (T.next a r) w)=stateWalk V (V.next (R.read a) r) w
    rw [ih,R.step]
theorem reader_onto {S U : Type} {T : Table S} {V : Table U} {m n} (R : Reader T V m n)
    (a : S) (c : Connected V) : Function.Surjective R.read := by
  intro u;obtain ⟨w,h⟩:=c (R.read a) u;exact ⟨_,(reads_walk R a w).trans h⟩

theorem readers_transport {S U A : Type} [Fintype S] [Fintype U] {T : Table S} {V : Table U} {W : Table A}
    {m n bits} (R : Reader T W m bits) (D : Reader V W n bits)
    (s : S) (u : U) (v : Valid true T) (z : Valid true V)
    (conn : Connected V) (sur : Function.Surjective D.read) :
    Census.FullMaps (groupFamily T s v m) (groupFamily V u z n) := by
  obtain ⟨b,hb⟩:=sur (R.read s);obtain ⟨w,hw⟩:=conn u b
  let x:=(registered true T s v).rootLabel
  obtain ⟨y,hy⟩:=reached (registered true V u z).rootLabel w
  have read : R.read x.val.1=D.read y.val.1 := by
    change R.read s=D.read y.val.1;rw [hy];change R.read s=D.read (stateWalk V u w);rw [hw,hb]
  obtain ⟨ps,h⟩:=E01.ReaderFamilies.short_of_readers R D read
  exact ⟨rootMotion x y,short_transports_unions m n x y h⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.FlagTree.invariant
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.readers_transport
