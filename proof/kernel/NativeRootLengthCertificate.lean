import NativeRankThreeCertificate

/-! Exact length-two vectors in the three normalized tangent root frames. -/
namespace SquareHex.RootCodes

def positives : Shape → List Z3
  | .cube => basis
  | .prism => basis ++ [(1,1,0)]
  | .trunc => basis ++ [(1,1,0),(0,1,1),(1,1,1)]
def signed (k : Shape) := positives k ++ (positives k).map Neg.neg
def den : Shape → ℤ | .cube => 8 | .prism => 6 | .trunc => 4
/-- Integral adjugate applied to the three measured Cartan pairings. -/
def adj : Shape → Z3 → Z3
  | .cube, (x,y,z) => (4*x,4*y,4*z)
  | .prism, (x,y,z) => (4*x+2*y,2*x+4*y,3*z)
  | .trunc, (x,y,z) => (3*x+2*y+z,2*x+4*y+2*z,x+2*y+3*z)

def lengthTest (k : Shape) (b : Z3) : Bool :=
  let g := gram k
  let w := adj k b
  decide (mat g w=den k • b) &&
    (decide (ip g w w≠2*(den k)^2) || (signed k).any (fun v => decide (mat g v=b)))
set_option maxRecDepth 25000 in
set_option maxHeartbeats 1000000 in
theorem lengths_checked : ∀ k : Fin 3, ∀ i j l : Fin 5, lengthTest (![Shape.cube,.prism,.trunc] k)
    (small i,small j,small l)=true := by decide

theorem length_receipt (k : Shape) (b : Z3) (h : bounded b) :
    mat (gram k) (adj k b)=den k • b ∧
      (ip (gram k) (adj k b) (adj k b)=2*(den k)^2 → ∃ v∈signed k, mat (gram k) v=b) := by
  obtain ⟨x,y,z⟩ := b
  obtain ⟨x₁,x₂,y₁,y₂,z₁,z₂⟩ := h
  let pack (v : ℤ) (lo : -2≤v) (hi : v≤2) : Fin 5 := ⟨(v+2).toNat,by omega⟩
  have id (v : ℤ) (lo : -2≤v) (hi : v≤2) : small (pack v lo hi)=v := by dsimp [small,pack]; omega
  have check : lengthTest k (x,y,z)=true := by
    have get (i : Fin 3) := lengths_checked i (pack x x₁ x₂) (pack y y₁ y₂) (pack z z₁ z₂)
    cases k
    · simpa only [id] using get 0
    · simpa only [id] using get 1
    · simpa only [id] using get 2
  simp [lengthTest] at check
  refine ⟨check.1,fun eq => ?_⟩
  obtain ⟨a,b,c,hv,he⟩ := check.2.resolve_left (not_not_intro eq)
  exact ⟨(a,b,c),hv,he⟩

def stage (g : Z3) (xs : List Z3) := xs ++ basis.flatMap (fun a => xs.map (refl g a))
theorem generated : ∀ i : Fin 3, let k := ![Shape.cube,.prism,.trunc] i
    (signed k).all (fun v => decide (v∈stage (gram k) (moves (gram k))))=true := by decide

theorem in_stage (k : Shape) {z : Z3} (h : z∈signed k) : z∈stage (gram k) (moves (gram k)) := by
  have check : (signed k).all (fun v => decide (v∈stage (gram k) (moves (gram k))))=true := by
    cases k
    · exact generated 0
    · exact generated 1
    · exact generated 2
  exact of_decide_eq_true (List.all_eq_true.mp check _ h)

end SquareHex.RootCodes
#print axioms SquareHex.RootCodes.lengths_checked
#print axioms SquareHex.RootCodes.generated
