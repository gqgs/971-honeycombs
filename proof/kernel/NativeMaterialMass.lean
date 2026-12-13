import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SquareHex.MaterialMass
noncomputable section

/-- Coordinates in the four unit-vertex frame over the longer metric's
quadratic field, with one common denominator. -/
structure Code where
  den : Nat
  coeff : List (Int × Int)
deriving Inhabited

def Code.a (v : Code) := (v.coeff.map Prod.fst).sum
def Code.b (v : Code) := (v.coeff.map Prod.snd).sum
def Code.mass (v : Code) : ℝ := ((v.a : ℝ) + v.b * Real.sqrt 33) / v.den
def Code.on (v : Code) : Prop := 0 < v.den ∧ v.a = v.den ∧ v.b = 0
instance (v : Code) : Decidable v.on := by unfold Code.on; infer_instance

/-- Directed rational lower bound for the numerator minus the denominator. -/
def Code.outside (v : Code) : Prop :=
  0 < v.den ∧ 0 < 1000*(v.a-(v.den : ℤ))+v.b*(if 0≤v.b then 5744 else 5745)
instance (v : Code) : Decidable v.outside := by unfold Code.outside; infer_instance

theorem on_mass {v : Code} (h : v.on) : v.mass=1 := by
  obtain ⟨d,a,b⟩:=h
  simp [Code.mass,a,b,(show (v.den:ℝ)≠0 by exact_mod_cast d.ne')]

theorem outside_mass {v : Code} (h : v.outside) : 1<v.mass := by
  obtain ⟨hd,gap⟩:=h
  have sq := Real.sq_sqrt (show (0:ℝ)≤33 by norm_num)
  have pos := Real.sqrt_nonneg (33:ℝ)
  have lo : (5744:ℝ) ≤ 1000*Real.sqrt 33 := by nlinarith
  have hi : 1000*Real.sqrt 33 ≤ 5745 := by nlinarith
  rw [Code.mass,lt_div_iff₀ (show (0:ℝ)<v.den by exact_mod_cast hd)]
  by_cases hb : 0≤v.b
  · rw [if_pos hb] at gap
    have bound := mul_le_mul_of_nonneg_left lo (show (0:ℝ)≤v.b by exact_mod_cast hb)
    have g : (0:ℝ)<1000*((v.a:ℝ)-v.den)+v.b*5744 := by exact_mod_cast gap
    linarith
  · rw [if_neg hb] at gap
    have bound := mul_le_mul_of_nonpos_left hi (show (v.b:ℝ)≤0 by exact_mod_cast (le_of_not_ge hb))
    have g : (0:ℝ)<1000*((v.a:ℝ)-v.den)+v.b*5745 := by exact_mod_cast gap
    linarith

end
end SquareHex.MaterialMass
#print axioms SquareHex.MaterialMass.on_mass
#print axioms SquareHex.MaterialMass.outside_mass
