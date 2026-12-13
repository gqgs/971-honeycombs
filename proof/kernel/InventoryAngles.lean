import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace FreeInventory
open Real
noncomputable section

/-- Solid angle from three length-three directions with mutual products g,h,k. -/
noncomputable def cornerArea (g h k : ℝ) : ℝ :=
  2 * arctan (√(729+2*g*h*k-9*(g^2+h^2+k^2)) / (27+3*(g+h+k)))

private def p7 (x : ℝ) := x - x^3/3 + x^5/5 - x^7/7
private def p9 (x : ℝ) := p7 x + x^9/9

private theorem dp7 (x : ℝ) : HasDerivAt p7 (1-x^2+x^4-x^6) x := by
  convert ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
    ((hasDerivAt_pow 5 x).div_const 5)).sub ((hasDerivAt_pow 7 x).div_const 7)) using 1 <;> ring

private theorem dp9 (x : ℝ) : HasDerivAt p9 (1-x^2+x^4-x^6+x^8) x := by
  convert (dp7 x).add ((hasDerivAt_pow 9 x).div_const 9) using 1 <;> ring

private theorem atan_bracket {x : ℝ} (hx : 0 ≤ x) : p7 x ≤ arctan x ∧ arctan x ≤ p9 x := by
  have d₁ (z : ℝ) := (hasDerivAt_arctan z).sub (dp7 z)
  have d₂ (z : ℝ) := (dp9 z).sub (hasDerivAt_arctan z)
  have m₁ : Monotone (fun z => arctan z - p7 z) :=
    monotone_of_deriv_nonneg (fun z => (d₁ z).differentiableAt) (by
      intro z
      change 0 ≤ deriv (arctan - p7) z
      rw [(d₁ z).deriv, sub_nonneg]
      have h : 0 < 1+z^2 := by positivity
      apply (le_div_iff₀ h).2
      nlinarith [show 0 ≤ z^8 by positivity])
  have m₂ : Monotone (fun z => p9 z - arctan z) :=
    monotone_of_deriv_nonneg (fun z => (d₂ z).differentiableAt) (by
      intro z
      change 0 ≤ deriv (p9 - arctan) z
      rw [(d₂ z).deriv, sub_nonneg]
      have h : 0 < 1+z^2 := by positivity
      apply (div_le_iff₀ h).2
      nlinarith [show 0 ≤ z^10 by positivity])
  have ha := m₁ hx
  have hb := m₂ hx
  simp [p7,p9] at ha hb
  exact ⟨by simpa [p7] using ha, by simpa [p9,p7] using hb⟩

private theorem angle_bounds :
    5046217 ≤ 10^8*arctan (5/99) ∧ 10^8*arctan (5/99) ≤ 5046218 ∧
    10308160 ≤ 10^8*arctan (3/29) ∧ 10^8*arctan (3/29) ≤ 10308161 ∧
    14189705 ≤ 10^8*arctan (1/7) ∧ 10^8*arctan (1/7) ≤ 14189706 := by
  have a := atan_bracket (show (0:ℝ)≤5/99 by norm_num)
  have b := atan_bracket (show (0:ℝ)≤3/29 by norm_num)
  have c := atan_bracket (show (0:ℝ)≤1/7 by norm_num)
  norm_num [p9,p7] at a b c
  rcases a with ⟨a,A⟩
  rcases b with ⟨b,B⟩
  rcases c with ⟨c,C⟩
  norm_num
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

private def pairOK (t u : Nat) : Bool :=
  let l := 5046217*t + 10308160*u
  let h := 5046218*t + 10308161*u
  let v := (628318530 - l) / 14189705
  decide (628318530 < l ∨ h + 14189706*v < 628318531 ∨
    (t=8 ∧ u=24 ∧ v=24 ∧ h+14189706*23 < 628318531))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_pairs : (List.range 125).all (fun t => (List.range 61).all (pairOK t)) = true := by decide +kernel

private theorem arithmetic {t u v : Nat}
    (lo : 5046217*t+10308160*u+14189705*v ≤ 628318530)
    (hi : 628318531 ≤ 5046218*t+10308161*u+14189706*v) :
    t=8 ∧ u=24 ∧ v=24 := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp checked_pairs t
    (List.mem_range.mpr (by omega))) u (List.mem_range.mpr (by omega))
  simp only [pairOK,decide_eq_true_eq] at H
  have hv : v ≤ (628318530 - (5046217*t+10308160*u)) / 14189705 :=
    (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
  omega

theorem corner_areas :
    cornerArea 8 8 8 = 2*arctan (5/99) ∧
    cornerArea 6 6 8 = 2*arctan (3/29) ∧
    cornerArea 6 6 7 = 2*arctan (1/7) := by
  have s₁ : Real.sqrt 25 = 5 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have s₂ : Real.sqrt 81 = 9 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have s₃ : Real.sqrt 144 = 12 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [cornerArea] <;> norm_num [s₁,s₂,s₃]

/-- Every finite spherical area budget using just these corner measures has
the old inventory. Counts may be zero in the hypothesis. -/
theorem inventory_of_area (t u v : Nat)
    (area : t*cornerArea 8 8 8 + u*cornerArea 6 6 8 + v*cornerArea 6 6 7 = 4*π) :
    t=8 ∧ u=24 ∧ v=24 := by
  rw [corner_areas.1,corner_areas.2.1,corner_areas.2.2] at area
  obtain ⟨a,A,b,B,c,C⟩ := angle_bounds
  have hl : (5046217:ℝ)*t + 10308160*u + 14189705*v < 628318531 := by
    nlinarith only [area,pi_lt_d20,
      mul_le_mul_of_nonneg_left a (Nat.cast_nonneg t : (0:ℝ)≤t),
      mul_le_mul_of_nonneg_left b (Nat.cast_nonneg u : (0:ℝ)≤u),
      mul_le_mul_of_nonneg_left c (Nat.cast_nonneg v : (0:ℝ)≤v)]
  have hu : (628318530:ℝ) < 5046218*t + 10308161*u + 14189706*v := by
    nlinarith only [area,pi_gt_d20,
      mul_le_mul_of_nonneg_left A (Nat.cast_nonneg t : (0:ℝ)≤t),
      mul_le_mul_of_nonneg_left B (Nat.cast_nonneg u : (0:ℝ)≤u),
      mul_le_mul_of_nonneg_left C (Nat.cast_nonneg v : (0:ℝ)≤v)]
  have h₁ : 5046217*t+10308160*u+14189705*v < 628318531 := by exact_mod_cast hl
  have h₂ : 628318530 < 5046218*t+10308161*u+14189706*v := by exact_mod_cast hu
  exact arithmetic (by omega) (by omega)

theorem area_iff (t u v : Nat) :
    t*cornerArea 8 8 8 + u*cornerArea 6 6 8 + v*cornerArea 6 6 7 = 4*π ↔
    t=8 ∧ u=24 ∧ v=24 := by
  refine ⟨inventory_of_area t u v, ?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  rw [corner_areas.1,corner_areas.2.1,corner_areas.2.2]
  have h0 : arctan (5/99:ℝ) + arctan (3/29) = arctan (13/84) := by
    rw [arctan_add (by norm_num)]
    norm_num
  have h1 : arctan (13/84:ℝ) + arctan (3/29) = arctan (37/141) := by
    rw [arctan_add (by norm_num)]
    norm_num
  have h2 : arctan (37/141:ℝ) + arctan (3/29) = arctan (44/117) := by
    rw [arctan_add (by norm_num)]
    norm_num
  have h3 : arctan (44/117:ℝ) + arctan (1/7) = arctan (17/31) := by
    rw [arctan_add (by norm_num)]
    norm_num
  have h4 : arctan (17/31:ℝ) + arctan (1/7) = arctan (3/4) := by
    rw [arctan_add (by norm_num)]
    norm_num
  have h5 : arctan (3/4:ℝ) + arctan (1/7) = arctan (1/1) := by
    rw [arctan_add (by norm_num)]
    norm_num
  norm_num [arctan_one] at h5 ⊢
  linarith

theorem inventory_of_fans (t u v a b c d e : Nat)
    (tet : 3*t=d+e) (um : 2*u=2*d+2*e) (uh : u=2*a+3*b+4*c+e)
    (vm : 2*v=4*a+2*b+2*d) (vh : v=2*b+4*c+2*e)
    (euler : 2*(a+b+c+d+e)=t+u+v+4) : t=8 ∧ u=24 ∧ v=24 := by omega

#print axioms corner_areas
#print axioms inventory_of_area
#print axioms area_iff
#print axioms inventory_of_fans
end
end FreeInventory
