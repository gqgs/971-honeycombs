import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic

/-! Integer certificates for three-dimensional simply-laced mirror systems.
The input is the off-diagonal of a normalized Gram matrix with diagonal 2. -/
namespace SquareHex.RootCodes
abbrev Z3 := ℤ × ℤ × ℤ
def dot (x y : Z3) := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2
def mat (g x : Z3) : Z3 :=
  (2*x.1+g.1*x.2.1+g.2.1*x.2.2,g.1*x.1+2*x.2.1+g.2.2*x.2.2,g.2.1*x.1+g.2.2*x.2.1+2*x.2.2)
def ip (g x y : Z3) := dot x (mat g y)
def basis : List Z3 := [(1,0,0),(0,1,0),(0,0,1)]
def refl (g x y : Z3) : Z3 := y-ip g x y • x
def moves (g : Z3) : List Z3 :=
  let pos := basis ++ basis.flatMap fun x => basis.map (refl g x)
  pos ++ pos.map Neg.neg

inductive Shape | cube | prism | trunc deriving DecidableEq, Repr
def gram : Shape → Z3 | .cube => (0,0,0) | .prism => (-1,0,0) | .trunc => (-1,0,-1)
inductive Certificate | null (v : Z3) | frame (k : Shape) (x y z : Z3)
def witness (g : Z3) : Certificate :=
  if g.1=2 then .null (1,-1,0) else if g.1= -2 then .null (1,1,0) else
  if g.2.1=2 then .null (1,0,-1) else if g.2.1= -2 then .null (1,0,1) else
  if g.2.2=2 then .null (0,1,-1) else if g.2.2= -2 then .null (0,1,1) else
  match g with
    | (-1,-1,-1) => .null (1,1,1)
    | (-1,-1,0) => .frame .trunc (0,1,0) (1,0,0) (0,0,1)
    | (-1,-1,1) => .frame .trunc (1,0,0) (0,1,0) (0,-1,1)
    | (-1,0,-1) => .frame .trunc (1,0,0) (0,1,0) (0,0,1)
    | (-1,0,0) => .frame .prism (1,0,0) (0,1,0) (0,0,1)
    | (-1,0,1) => .frame .trunc (1,0,0) (0,1,0) (0,0,-1)
    | (-1,1,-1) => .frame .trunc (1,0,0) (0,1,0) (0,-1,-1)
    | (-1,1,0) => .frame .trunc (0,1,0) (1,0,0) (0,0,-1)
    | (-1,1,1) => .null (1,1,-1)
    | (0,-1,-1) => .frame .trunc (1,0,0) (0,0,1) (0,1,0)
    | (0,-1,0) => .frame .prism (1,0,0) (0,0,1) (0,1,0)
    | (0,-1,1) => .frame .trunc (1,0,0) (0,0,1) (0,-1,0)
    | (0,0,-1) => .frame .prism (0,1,0) (0,0,1) (1,0,0)
    | (0,0,0) => .frame .cube (1,0,0) (0,1,0) (0,0,1)
    | (0,0,1) => .frame .prism (0,1,0) (0,0,-1) (1,0,0)
    | (0,1,-1) => .frame .trunc (1,0,0) (0,0,-1) (0,-1,0)
    | (0,1,0) => .frame .prism (1,0,0) (0,0,-1) (0,1,0)
    | (0,1,1) => .frame .trunc (1,0,0) (0,0,-1) (0,1,0)
    | (1,-1,-1) => .frame .trunc (1,0,0) (0,0,1) (0,-1,-1)
    | (1,-1,0) => .frame .trunc (0,1,0) (-1,0,0) (0,0,-1)
    | (1,-1,1) => .null (1,-1,1)
    | (1,0,-1) => .frame .trunc (1,0,0) (0,-1,0) (0,0,-1)
    | (1,0,0) => .frame .prism (1,0,0) (0,-1,0) (0,0,1)
    | (1,0,1) => .frame .trunc (1,0,0) (0,-1,0) (0,0,1)
    | (1,1,-1) => .null (1,-1,-1)
    | (1,1,0) => .frame .trunc (0,1,0) (-1,0,0) (0,0,1)
    | (1,1,1) => .frame .trunc (1,0,0) (0,-1,0) (0,1,-1)
    | _ => .null (0,0,0)
def valid (g : Z3) : Certificate → Bool
  | .null v => decide (v≠0 ∧ ip g v v=0)
  | .frame k x y z => decide (x∈moves g ∧ y∈moves g ∧ z∈moves g ∧
      (ip g x y,ip g x z,ip g y z)=gram k)
def small (i : Fin 5) : ℤ := (i.val:ℤ)-2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem frames_checked : ∀ i j k : Fin 5,
    let g : Z3 := (small i,small j,small k)
    valid g (witness g)=true := by decide

def bounded (v : Z3) := -2≤v.1 ∧ v.1≤2 ∧ -2≤v.2.1 ∧ v.2.1≤2 ∧ -2≤v.2.2 ∧ v.2.2≤2
theorem of_bounds {g : Z3} (h : bounded g) : valid g (witness g)=true := by
  obtain ⟨x,y,z⟩ := g
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  let pack (v : ℤ) (lo : -2≤v) (hi : v≤2) : Fin 5 := ⟨(v+2).toNat,by omega⟩
  have id (v : ℤ) (lo : -2≤v) (hi : v≤2) : small (pack v lo hi)=v := by dsimp [small,pack]; omega
  simpa only [id] using frames_checked (pack x h₁ h₂) (pack y h₃ h₄) (pack z h₅ h₆)

end SquareHex.RootCodes
#print axioms SquareHex.RootCodes.frames_checked
