import TwinProduct139x139C0
import TwinProduct139x139C1
import TwinProduct139x139C2
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.P139x139
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
abbrev K := Fin 3
def root : K→Fin 132 := (fun i=>(#[0,5,121])[i.val]!)
def kind : Fin 132→Option K := (fun i=>(#[some 0,none,none,none,none,some 1,none,some 1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 2,none,none,none,none,none,none,none,some 1,none,some 1])[i.val]!)
def path : Fin 132→List I4 := (fun i=>(#[[],[2,3],[3],[],[],[],[2,3],[2],[2,3],[3],[],[3],[],[],[],[3],[],[3],[],[],[],[],[],[],[3],[],[3],[3],[],[],[],[],[3],[],[],[],[],[3],[2,3],[],[],[],[],[],[],[],[3],[],[3],[2,3],[2,3],[],[3],[],[3],[2,3],[2,3],[3],[],[3],[],[],[3],[],[3],[2,3],[2,3],[3],[],[3],[],[],[3],[],[3],[2,3],[2,3],[3],[],[3],[],[2,3],[3],[],[],[],[],[2,3],[2,3],[3],[],[3],[],[],[],[],[],[],[],[3],[],[3],[],[],[],[],[],[],[3],[],[3],[3],[],[],[],[],[3],[],[],[3],[2,3],[],[],[],[],[3],[],[3],[2,3],[1,0,1],[2,3],[2,1,0,1]])[i.val]!)
def check (t : Fin 132) := match kind t with | none=>decide (R139.T.tag (stateWalk R139.T 0 (path t))≠R139.T.tag (stateWalk R139.T t (path t))) | some i=>decide (stateWalk R139.T 0 (path t)=0 ∧ stateWalk R139.T t (path t)=root i)
theorem fixed (t : Fin 132) : match kind t with | none=>R139.T.tag (stateWalk R139.T 0 (path t))≠R139.T.tag (stateWalk R139.T t (path t)) | some i=>stateWalk R139.T 0 (path t)=0 ∧ stateWalk R139.T t (path t)=root i := by
  have h:=(by decide +kernel : ∀ a,check a=true) t;cases e : kind t <;> simpa [check,e] using h
def chart : (i : K)→Certificates.Chart R139.T R139.T R139.forest.label R139.forest.label 0 (root i) :=
  Fin.cases C0.chart (Fin.cases C1.chart (Fin.cases C2.chart (fun i=>Fin.elim0 i)))
def test (w z : Nat) := ∃ i,Certificates.Agrees (chart i) w z
theorem checks (w z : Nat) : (∃ t ps,shortChecks R139.T R139.T (Certificates.maskAt R139.forest.label w) (Certificates.maskAt R139.forest.label z) 0 t ps) ↔ test w z := by
  rw [Certificates.root_cases (T:=R139.T) (V:=R139.T) (a:=0) root kind path (fun t=>by have h:=fixed t;cases e : kind t <;> simpa [e] using h)]
  exact exists_congr (fun i=>(chart i).exact w z)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.P139x139
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.P139x139.fixed
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.P139x139.checks
