import VariableWedges
import DyadicAngles

namespace FreeInventory.Variable
open Real FreeInventory.Dyadic
noncomputable section

def qlabels : Wedge → ℚ × ℚ × ℚ
  | .t33 => (1,1,1) | .u36 => (1,3,3) | .u66 => (3,3,1)
  | .v46 => (2,3,3) | .v66 => (3,3,2)

def qp (w : Wedge) (t : ℚ) := let (a,b,c) := qlabels w; a+b-c-a*b*t
def qd (w : Wedge) (t : ℚ) := let (a,b,_) := qlabels w; a*b*(2-a*t)*(2-b*t)

theorem rational_cos (w : Wedge) (t : ℚ) :
    cosine w (t:ℝ) = (qp w t : ℝ) / √(qd w t : ℝ) := by
  cases w <;> simp [cosine,P,D,labels,qp,qd,qlabels]

abbrev scale : Int := 2^100
abbrev depth : Nat := 20

/-- An external producer proposes the absolute-cosine seed and final bin.
The kernel checks two squared seed inequalities and all twenty folds. -/
def probe (w : Wedge) (t : ℚ) (a b : Int) (k : Nat) : Bool :=
  let p := qp w t
  let d := qd w t
  decide (0≤a ∧ 0≤b ∧ 0<d ∧ (a:ℚ)^2*d ≤ (p*scale)^2 ∧ (p*scale)^2 ≤ (b:ℚ)^2*d) &&
    (if 0≤p then bin scale depth a b else bin scale depth (-b) (-a)) == some k

private theorem seed_bounds {p d s a b : ℝ} (ds : 0<d) (sp : 0<s) (ap : 0≤a) (bp : 0≤b)
    (low : a^2*d ≤ (p*s)^2) (high : (p*s)^2 ≤ b^2*d) :
    a ≤ |p/√d| * s ∧ |p/√d| * s ≤ b := by
  have r := sqrt_pos_of_pos ds
  have id : (|p/√d| * s)^2*d = (p*s)^2 := by
    rw [mul_pow,sq_abs,div_pow,sq_sqrt ds.le,mul_pow]
    field_simp [ds.ne']
  rw [←id] at low high
  have vp := mul_nonneg (abs_nonneg (p/√d)) sp.le
  exact ⟨(sq_le_sq₀ ap vp).mp ((mul_le_mul_iff_left₀ ds).mp low),
    (sq_le_sq₀ vp bp).mp ((mul_le_mul_iff_left₀ ds).mp high)⟩

theorem probe_sound {w : Wedge} {t : ℚ} (ht : (t:ℝ)∈domain) {a b : Int} {k : Nat}
    (ok : probe w t a b k = true) : Encloses depth k (angle w t) := by
  simp only [probe,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨ap,bp,dp,lo,hi⟩,run⟩ := ok
  have ds : 0 < (qd w t:ℝ) := by exact_mod_cast dp
  have A : (a:ℝ)^2*(qd w t:ℝ) ≤ ((qp w t:ℝ)*(scale:ℝ))^2 := by exact_mod_cast lo
  have B : ((qp w t:ℝ)*(scale:ℝ))^2 ≤ (b:ℝ)^2*(qd w t:ℝ) := by exact_mod_cast hi
  obtain ⟨L,H⟩ := seed_bounds ds (by norm_num : (0:ℝ)<scale) (by exact_mod_cast ap) (by exact_mod_cast bp) A B
  have eq := (cos_angle w ht).trans (rational_cos w t)
  have θ := angle_bounds w ht
  have θ0 : 0≤angle w t := by linarith [pi_pos]
  by_cases pos : 0≤qp w t
  · rw [if_pos pos] at run
    rw [abs_of_nonneg (div_nonneg (by exact_mod_cast pos) (sqrt_nonneg _)),←eq] at L H
    exact bin_sound scale (by norm_num [scale]) depth _ _ _ θ0 θ.2.le L H run
  · rw [if_neg pos] at run
    have pn : (qp w t:ℝ)≤0 := by exact_mod_cast (le_of_lt (lt_of_not_ge pos))
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg pn (sqrt_nonneg _)),←eq] at L H
    apply bin_sound scale (by norm_num [scale]) depth _ _ _ θ0 θ.2.le _ _ run <;> simp only [Int.cast_neg] <;> linarith only [L,H]

#print axioms probe_sound
end
end FreeInventory.Variable
