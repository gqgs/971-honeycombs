import E01MaterialSphereChecks
import Mathlib.Tactic.LinearCombination

namespace SquareHex.E01Mass.Centered
open SquareHex.MaterialMass
abbrev Q33 := Int × Int
def ofInt (n : Int) : Q33 := (n,0)
def add (a b : Q33) : Q33 := (a.1+b.1,a.2+b.2)
def sub (a b : Q33) : Q33 := (a.1-b.1,a.2-b.2)
def scale (n : Int) (a : Q33) : Q33 := (n*a.1,n*a.2)
def mul (a b : Q33) : Q33 := (a.1*b.1+33*a.2*b.2,a.1*b.2+a.2*b.1)
def sq (a : Q33) := mul a a
noncomputable def value (a : Q33) : ℝ := a.1+a.2*Real.sqrt 33
@[simp] theorem value_ofInt (a : Int) : value (ofInt a)=(a:ℝ) := by simp [ofInt,value]
@[simp] theorem value_add (a b : Q33) : value (add a b)=value a+value b := by simp [add,value];ring
@[simp] theorem value_sub (a b : Q33) : value (sub a b)=value a-value b := by simp [sub,value];ring
@[simp] theorem value_scale (n : Int) (a : Q33) : value (scale n a)=n*value a := by simp [scale,value];ring
@[simp] theorem value_mul (a b : Q33) : value (mul a b)=value a*value b := by
  simp [mul,value]
  linear_combination -((a.2:ℝ)*b.2)*Real.sq_sqrt (by norm_num : (0:ℝ)≤33)
@[simp] theorem value_sq (a : Q33) : value (sq a)=(value a)^2 := by simp [sq,pow_two]

def tag (k : Key) : Fin 4 := (#[0,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3] : Array (Fin 4))[k.val]!
def total (v : Code) : Q33 := (v.a,v.b)
def entry (v : Code) (j : Nat) : Q33 := v.coeff[j]?.getD (0,0)
def x (t : Fin 4) (v : Code) := sub (scale 2 (entry v (if t=3 then 2 else 1))) (scale (if t=0 then 1 else 2) (total v))
def y (t : Fin 4) (v : Code) := sub (scale 2 (entry v (if t=3 then 3 else if t=2 then 3 else 2))) (scale (if t=0 then 1 else 2) (total v))
def z (t : Fin 4) (v : Code) := sub (scale 2 (entry v (if t=3 then 1 else if t=2 then 2 else 3))) (total v)
def moment (t : Fin 4) (v : Code) := sub (add (add (sq (x t v)) (sq (y t v))) (sq (z t v)))
    (if t=0 then ofInt 0 else mul (x t v) (y t v))
def baseNorm (t : Fin 4) : Int := if t=0 then 6 else 10
def residual (t : Fin 4) (v : Code) := add
    (scale 8 (sub (sq (total v)) (sq (ofInt v.den))))
    (mul (5,1) (sub (scale (baseNorm t) (sq (total v))) (scale 2 (moment t v))))

set_option maxRecDepth 16384
set_option maxHeartbeats 0
/-- Exact positive denominator and future-unit quadratic equation for every local input. -/
theorem unit_codes : ∀ k : Key,∀ i ∈ material k,
    0<(code i).den ∧ residual (tag k) (code i)=ofInt 0 := by decide +kernel

end SquareHex.E01Mass.Centered
#print axioms SquareHex.E01Mass.Centered.value_mul
#print axioms SquareHex.E01Mass.Centered.unit_codes
