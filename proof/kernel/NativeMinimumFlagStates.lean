import NativeFacetProductChart
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Certificates
open Set _root_.Census _root_.Census.Geometry Canonical PairSearch KleinFans Template Internal
open private walk_append walk_reverse from NativeFlagLanguageComparison
variable {S U : Type} {T : Table S} {V : Table U} {m : S→Bool} {n : U→Bool}
def behavior (T : Table S) (m : S→Bool) (a : S) (w : List I4) : I4×Bool :=
  let t:=stateWalk T a w;(T.tag t,m t)
theorem equal_after {a : S} {b : U} (h : behavior T m a=behavior V n b) (w : List I4) :
    behavior T m (stateWalk T a w)=behavior V n (stateWalk V b w) := by
  funext p;simpa only [behavior,walk_append] using congrFun h (w++p)
theorem behavior_of_check {a : S} {b : U} {ps} (h : shortChecks T V m n a b ps) :
    behavior T m a=behavior V n b := by
  funext w;exact (h.2 _ (AtomicPhysical.observation h h.1 w)).1
theorem check_of_behavior [Fintype S] [Fintype U] {a : S} {b : U} (h : behavior T m a=behavior V n b) :
    ∃ ps,shortChecks T V m n a b ps := by
  classical
  let R (p : S×U):=behavior T m p.1=behavior V n p.2
  refine ⟨Finset.univ.filter R,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,?_⟩
  intro p hp
  have eq : behavior T m p.1=behavior V n p.2 := (Finset.mem_filter.mp hp).2
  exact ⟨congrFun eq [],fun r=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,equal_after eq [r]⟩⟩
theorem minimal_of_root {s : S} (valid : Valid true T) (conn : Connected T)
    (sep : ∀ a,behavior T m s=behavior T m a → s=a) : Function.Injective (behavior T m) := by
  intro a b eq
  obtain ⟨p,hp⟩:=conn a s
  have h:=equal_after eq p
  rw [hp] at h
  have same:=(congrArg (fun t=>stateWalk T t p.reverse) (hp.trans (sep _ h)))
  simpa only [walk_reverse valid] using same
theorem min_size [Fintype S] [Fintype U] {a : S} {b : U} (sep : Function.Injective (behavior T m))
    (conn : Connected T) (h : behavior T m a=behavior V n b) : Fintype.card S≤Fintype.card U := by
  classical
  choose w hit using conn a
  let f (s : S):=stateWalk V b (w s)
  have eq (s : S) : behavior T m s=behavior V n (f s) := ((congrArg (behavior T m) (hit s)).symm.trans (equal_after h (w s)))
  exact Fintype.card_le_of_injective f (fun x y same=>sep ((eq x).trans ((congrArg _ same).trans (eq y).symm)))
theorem no_nontrivial_lift {s : S} {u : U} (sep : Function.Injective (behavior T m)) (h : behavior T m s=behavior V n u)
    (p : List I4) (loop : stateWalk V u p=u) : stateWalk T s p=s := by
  have e:=equal_after h p
  rw [loop] at e;exact sep (e.trans h.symm)
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Certificates
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Certificates.minimal_of_root
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Certificates.min_size
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Certificates.no_nontrivial_lift
