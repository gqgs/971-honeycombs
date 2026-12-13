import TwinProduct137x137C0
import TwinProduct137x137C1
import TwinProduct137x137C2
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.P137x137
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
abbrev K := Fin 3
def root : K→Fin 132 := (fun i=>(#[0,5,121])[i.val]!)
def kind : Fin 132→Option K := (fun i=>(#[some 0,none,none,none,none,some 1,none,some 1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 2,none,none,none,none,none,none,none,some 1,none,some 1])[i.val]!)
def path : Fin 132→List I4 := (fun i=>(#[[],[2,3],[3],[],[],[],[2,3],[2],[2,3],[3],[],[3],[],[],[],[3],[],[3],[],[],[],[],[],[],[3],[],[3],[3],[],[],[],[],[3],[],[],[],[],[3],[2,3],[],[],[],[],[],[],[],[3],[],[3],[2,3],[2,3],[],[3],[],[3],[2,3],[2,3],[3],[],[3],[],[],[3],[],[3],[2,3],[2,3],[3],[],[3],[],[],[3],[],[3],[2,3],[2,3],[3],[],[3],[],[2,3],[3],[],[],[],[],[2,3],[2,3],[3],[],[3],[],[],[],[],[],[],[],[3],[],[3],[],[],[],[],[],[],[3],[],[3],[3],[],[],[],[],[3],[],[],[3],[2,3],[],[],[],[],[3],[],[3],[2,3],[1,0,1],[2,3],[2,1,0,1]])[i.val]!)
def check (t : Fin 132) := match kind t with | none=>decide (R137.T.tag (stateWalk R137.T 0 (path t))≠R137.T.tag (stateWalk R137.T t (path t))) | some i=>decide (stateWalk R137.T 0 (path t)=0 ∧ stateWalk R137.T t (path t)=root i)
theorem fixed (t : Fin 132) : match kind t with | none=>R137.T.tag (stateWalk R137.T 0 (path t))≠R137.T.tag (stateWalk R137.T t (path t)) | some i=>stateWalk R137.T 0 (path t)=0 ∧ stateWalk R137.T t (path t)=root i := by
  have h:=(by decide +kernel : ∀ a,check a=true) t;cases e : kind t <;> simpa [check,e] using h
def chart : (i : K)→Certificates.Chart R137.T R137.T R137.forest.label R137.forest.label 0 (root i) :=
  Fin.cases C0.chart (Fin.cases C1.chart (Fin.cases C2.chart (fun i=>Fin.elim0 i)))
def test (w z : Nat) := ∃ i,Certificates.Agrees (chart i) w z
theorem checks (w z : Nat) : (∃ t ps,shortChecks R137.T R137.T (Certificates.maskAt R137.forest.label w) (Certificates.maskAt R137.forest.label z) 0 t ps) ↔ test w z := by
  rw [Certificates.root_cases (T:=R137.T) (V:=R137.T) (a:=0) root kind path (fun t=>by have h:=fixed t;cases e : kind t <;> simpa [e] using h)]
  exact exists_congr (fun i=>(chart i).exact w z)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.P137x137
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.P137x137.fixed
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.P137x137.checks
