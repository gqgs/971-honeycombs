import NativeE15Shared0
import NativeE15Shared1
import NativeE15Shared2
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem shared : ∀ u,(hd u).Shared := by intro u;fin_cases u;exact shared0;exact shared1;exact shared2
private theorem root_val : ∀ u,rd u 0=rootImage u := by decide +kernel
private theorem root_inj : Function.Injective rootImage := by intro a b;fin_cases a <;> fin_cases b <;> decide
private theorem connected : ∀ a,walk (T id) 0 (route a)=a := by
  have h : (List.finRange 264).all (fun a=>decide (walk (T id) 0 (route a)=a))=true := by decide +kernel
  exact fun a=>of_decide_eq_true (List.all_eq_true.mp h a (List.mem_finRange _))
private theorem pass : ∀ k,(tests k).all (Test.run (T id) 0)=true := by decide +kernel
private theorem only : ∀ k b,(tests k).all (Test.run (fastRef k) b)=true → ∃ u,rootImage u=b := by decide +kernel
theorem retained_maps {k} {f : S→Fin 66} (h : Retains (T id) (fastRef k) f) : ∃ u,f=rd u := by
  obtain ⟨u,hu⟩:=only k _ (List.all_eq_true.mpr (fun t ht=>t.forward h 0 (List.all_eq_true.mp (pass k) t ht)))
  refine ⟨u,funext fun a=>?_⟩
  have h' : Retains (T id) (fastRef k) (rd u) := (hd u).retained (shared u) k
  have eq : f 0=rd u 0 := hu.symm.trans (root_val u).symm
  calc
    f a = f (walk (T id) 0 (route a)) := congrArg f (connected a).symm
    _ = walk (fastRef k) (f 0) (route a) := walk_transport h _ _
    _ = walk (fastRef k) (rd u 0) (route a) := congrArg (fun b=>walk (fastRef k) b (route a)) eq
    _ = rd u (walk (T id) 0 (route a)) := (walk_transport h' _ _).symm
    _ = rd u a := congrArg (rd u) (connected a)
theorem roots_injective {u v : U} (h : rd u 0=rd v 0) : u=v :=
  root_inj ((root_val u).symm.trans (h.trans (root_val v)))
theorem reachable (z : S→S) (a : S) : ∃ w,stateWalk (T z) 0 w=a :=
  ⟨_,((hd 0).walk_full z 0 (route a)).trans (connected a)⟩

end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15.retained_maps
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15.shared
