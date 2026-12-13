import SevenPhysicalCensus
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch Internal
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
inductive Observer where
  | leaf (label : Nat)
  | ask (walk : List I4) (tag : I4) (bit : Bool) (yes no : Observer)
def Observer.run {S} (q : Observer) (T : Table S) (m : S→Bool) (a : S) : Nat := match q with
  | .leaf k=>k
  | .ask w t b yes no=>let z:=stateWalk T a w
                        if (T.tag z,m z)=(t,b) then yes.run T m a else no.run T m a
theorem Observer.invariant {S U} {T : Table S} {V : Table U} {m n} {a u ps}
    (c : shortChecks T V m n a u ps) (q : Observer) : q.run T m a=q.run V n u := by
  induction q with
  | leaf=>rfl
  | ask w t b yes no hy hn=>
    have read := (c.2 _ (AtomicPhysical.observation c c.1 w)).1
    simp only [Observer.run,read,hy,hn]
def Observer.test (q : Observer) (k : Nat) : Probe := match q with
  | .leaf c=>.leaf (decide (c=k))
  | .ask w t b y n=>.ask w t b (y.test k) (n.test k)
theorem Observer.test_run {S} (q : Observer) (k : Nat) (T : Table S) (m : S→Bool) (a : S) :
    (q.test k).run T m a=decide (q.run T m a=k) := by
  induction q with
  | leaf=>rfl
  | ask w t b yes no hy hn=>simp only [Observer.test,Probe.run,Observer.run];split <;> assumption
def Model.withObserver (X : Model) (q : Observer) : Model :=
  {X with probe:=q.test (q.run X.T X.mask X.root),yes:=by rw [Observer.test_run];simp}

theorem Model.observer_separates (X Y : Model) (q : Observer)
    (distinct : ∀ a,q.run Y.T Y.mask a ≠ q.run X.T X.mask X.root) : ¬Census.FullMaps X.family Y.family := by
  apply (X.withObserver q).separates Y
  intro a;change (q.test _).run _ _ _=false
  rw [Observer.test_run];simpa using distinct a

theorem Model.observer_excludes_core (X : Model) (q : Observer) (positive : q.run X.T X.mask X.root≠0)
    (one : ∀ j a,q.run (rowTable j) (ownerBit j) a=0)
    (two : ∀ j a,q.run E04.fast (E04.FourWords.color j) a=0)
    (three : ∀ j a,q.run (fastRef j) (fastMarks j) a=0)
    (i : Census.Core) : ¬Census.FullMaps X.family (Census.coreFamily i) := by
  apply (X.withObserver q).outside _ _ _ i
  · intro j a;change (q.test _).run _ _ _=false;rw [Observer.test_run,one];simp [Ne.symm positive]
  · intro j a;change (q.test _).run _ _ _=false;rw [Observer.test_run,two];simp [Ne.symm positive]
  · intro j a;change (q.test _).run _ _ _=false;rw [Observer.test_run,three];simp [Ne.symm positive]
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Observer.invariant
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Model.observer_excludes_core
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Model.observer_separates
