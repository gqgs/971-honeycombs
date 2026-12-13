import E01CenteredUnitCodes
namespace SquareHex.E01Mass.Centered
abbrev Normal := Int × Int × Int
private def normals : Array Normal := #[(1,1,1),(-1,1,1),(1,-1,1),(1,1,-1),(-1,-1,1),(-1,1,-1),(1,-1,-1),(-1,-1,-1),(1,1,6),(-1,2,6),(2,-1,6),(-2,1,6),(1,-2,6),(-1,-1,6),(1,1,2),(-1,2,1),(2,-1,1),(-1,2,2),(2,-1,2),(-1,2,-2),(2,-1,-2),(-2,1,1),(1,-2,1),(-2,1,2),(1,-2,2),(-2,1,-2),(1,-2,-2),(-1,-1,2),(1,1,-6),(-1,2,-6),(2,-1,-6),(-1,2,-1),(2,-1,-1),(1,1,-2),(-2,1,-6),(1,-2,-6),(-2,1,-1),(1,-2,-1),(-1,-1,-6),(-1,-1,-2)]
private def normalRows : Array (Array Nat) := #[#[0,1,2,3,4,5,6,7],#[8,9,10,11,12,13,0,14,15,16,3,17,18,19,20,21,22,23,24,4,25,26,27,7],#[0,28,9,10,3,29,30,31,32,33,11,12,34,35,19,20,4,36,37,38,7,25,26,39],#[0,8,15,16,3,9,10,31,32,28,21,22,11,12,19,20,4,36,37,13,7,25,26,38],#[0,8,15,16,3,9,10,19,20,21,22,11,12,4,25,26,13,7],#[0,9,10,3,31,32,28,11,12,19,20,4,36,37,7,25,26,38],#[0,9,10,3,19,20,11,12,4,25,26,7],#[8,9,10,11,12,13,0,14,15,3,16,17,18,19,20,21,22,23,24,25,4,26,27,7],#[0,28,9,3,10,29,30,31,32,33,11,12,34,35,19,20,36,4,37,38,7,25,26,39],#[0,8,15,3,16,9,10,31,32,28,21,22,11,12,19,20,36,4,37,13,7,25,26,38],#[0,8,15,3,16,9,10,19,20,21,22,11,12,25,4,26,13,7],#[0,9,3,10,31,32,28,11,12,19,20,36,4,37,7,25,26,38],#[0,9,3,10,19,20,11,12,25,4,26,7],#[8,9,10,11,12,13,0,14,3,15,16,17,18,19,20,21,22,23,24,25,26,4,27,7],#[0,28,3,9,10,29,30,31,32,33,11,12,34,35,19,20,36,37,4,38,7,25,26,39],#[0,8,3,15,16,9,10,31,32,28,21,22,11,12,19,20,36,37,4,13,7,25,26,38],#[0,8,3,15,16,9,10,19,20,21,22,11,12,25,26,4,13,7],#[0,3,9,10,31,32,28,11,12,19,20,36,37,4,7,25,26,38],#[0,3,9,10,19,20,11,12,25,26,4,7]]
def normal (k : Key) (i : Id) : Normal := normals[(normalRows[k.val]!)[(material k).idxOf i]!]!
def heightNumerator (n : Normal) (t : Fin 4) (v : SquareHex.MaterialMass.Code) :=
  add (add (scale n.1 (x t v)) (scale n.2.1 (y t v))) (scale n.2.2 (z t v))
def gap (k : Key) (i j : Id) :=
  let h:=heightNumerator (normal k i) (tag k)
  sub (mul (h (code i)) (total (code j))) (mul (h (code j)) (total (code i)))
def positive (a : Q33) := 0 < 1000*a.1+a.2*(if 0≤a.2 then 5744 else 5745)
instance (a : Q33) : Decidable (positive a) := by unfold positive;infer_instance
theorem value_pos {a : Q33} (h : positive a) : 0<value a := by
  have sq:=Real.sq_sqrt (show (0:ℝ)≤33 by norm_num)
  have pos:=Real.sqrt_nonneg (33:ℝ)
  have lo : (5744:ℝ)≤1000*Real.sqrt 33 := by nlinarith
  have hi : 1000*Real.sqrt 33≤5745 := by nlinarith
  unfold positive at h
  unfold value
  by_cases hb : 0≤a.2
  · rw [if_pos hb] at h
    have b:=mul_le_mul_of_nonneg_left lo (show (0:ℝ)≤a.2 by exact_mod_cast hb)
    have g : (0:ℝ)<1000*a.1+a.2*5744 := by exact_mod_cast h
    linarith
  · rw [if_neg hb] at h
    have b:=mul_le_mul_of_nonpos_left hi (show (a.2:ℝ)≤0 by exact_mod_cast le_of_not_ge hb)
    have g : (0:ℝ)<1000*a.1+a.2*5745 := by exact_mod_cast h
    linarith
set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem strict_normals : ∀ k : Key,∀ i∈material k,∀ j∈material k,
    i≠j → positive (gap k i j) := by decide +kernel
end SquareHex.E01Mass.Centered
#print axioms SquareHex.E01Mass.Centered.value_pos
#print axioms SquareHex.E01Mass.Centered.strict_normals
