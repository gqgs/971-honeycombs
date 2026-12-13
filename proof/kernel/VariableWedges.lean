import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace FreeInventory.Variable
open Real Set
noncomputable section

inductive Wedge | t33 | u36 | u66 | v46 | v66
  deriving DecidableEq, Repr

def labels : Wedge → ℝ × ℝ × ℝ
  | .t33 => (1,1,1) | .u36 => (1,3,3) | .u66 => (3,3,1)
  | .v46 => (2,3,3) | .v66 => (3,3,2)

def P (a b c t : ℝ) := a+b-c-a*b*t
def D (a b t : ℝ) := a*b*(2-a*t)*(2-b*t)
def D' (a b t : ℝ) := a*b*((-a)*(2-b*t)+(2-a*t)*(-b))

def cosine (w : Wedge) (t : ℝ) := let (a,b,c) := labels w; P a b c t / √(D a b t)
def angle (w : Wedge) (t : ℝ) := arccos (cosine w t)
abbrev domain : Set ℝ := Icc 0 (1/2)

private theorem dp (a b c t : ℝ) : HasDerivAt (P a b c) (-a*b) t := by
  convert (hasDerivAt_const t (a+b-c)).sub ((hasDerivAt_id t).const_mul (a*b)) using 1 <;> ring

private theorem dd (a b t : ℝ) : HasDerivAt (D a b) (D' a b t) t := by
  have l (x : ℝ) := (hasDerivAt_const t (2:ℝ)).sub ((hasDerivAt_id t).const_mul x)
  convert ((l a).mul (l b)).const_mul (a*b) using 1
  · funext z; dsimp [D]; ring
  · dsimp [D']; ring

private theorem cos_decreases (a b c : ℝ)
    (pos : ∀ t ∈ domain, 0 < D a b t)
    (neg : ∀ t ∈ domain, 2*(-a*b)*D a b t - P a b c t * D' a b t < 0) :
    StrictAntiOn (fun t => P a b c t / √(D a b t)) domain := by
  have der (t : ℝ) (ht : t∈domain) :=
    (dp a b c t).div ((dd a b t).sqrt (pos t ht).ne') (sqrt_pos_of_pos (pos t ht)).ne'
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun t ht => (der t ht).continuousAt.continuousWithinAt)
  intro t ht
  have h := interior_subset ht
  change deriv ((P a b c) / (fun z => √(D a b z))) t < 0
  rw [(der t h).deriv]
  have r := sqrt_pos_of_pos (pos t h)
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos r)
  have hn := neg t h
  have hs := sq_sqrt (pos t h).le
  apply (mul_lt_mul_iff_left₀ (show 0 < 2*√(D a b t) by positivity)).mp
  calc
    _ = 2*(-a*b)*(√(D a b t))^2 - P a b c t * D' a b t := by field_simp [r.ne']
    _ < 0*(2*√(D a b t)) := by rw [hs]; simpa only [zero_mul] using hn

theorem cosine_strict (w : Wedge) : StrictAntiOn (cosine w) domain := by
  cases w <;> apply cos_decreases <;> intro t ht <;> obtain ⟨lo,hi⟩ := ht <;>
    dsimp [D,P,D'] <;> first | positivity | nlinarith

private theorem low_endpoint (w : Wedge) : -1 < cosine w (1/2) := by
  let a := (labels w).1
  let b := (labels w).2.1
  let c := (labels w).2.2
  have pos : 0 < D a b (1/2) := by cases w <;> norm_num [a,b,D,labels]
  have h : (-P a b c (1/2))^2 < D a b (1/2) := by cases w <;> norm_num [a,b,c,P,D,labels]
  have h' := lt_sqrt_of_sq_lt h
  change -1 < P a b c (1/2) / _
  apply (lt_div_iff₀ (sqrt_pos_of_pos pos)).2
  linarith

private theorem high_endpoint (w : Wedge) : cosine w 0 ≤ 5/6 := by
  let a := (labels w).1
  let b := (labels w).2.1
  let c := (labels w).2.2
  have pos : 0 < D a b 0 := by cases w <;> norm_num [a,b,D,labels]
  have h : (6*P a b c 0/5)^2 ≤ D a b 0 := by cases w <;> norm_num [a,b,c,P,D,labels]
  have h' := le_sqrt_of_sq_le h
  change P a b c 0 / _ ≤ 5/6
  apply (div_le_iff₀ (sqrt_pos_of_pos pos)).2
  linarith

private theorem cosine_box (w : Wedge) {t : ℝ} (ht : t ∈ domain) :
    -1 < cosine w t ∧ cosine w t ≤ 5/6 := by
  have h := (cosine_strict w).antitoneOn
  exact ⟨lt_of_lt_of_le (low_endpoint w) (h ht ⟨by norm_num,le_rfl⟩ ht.2),
    le_trans (h ⟨le_rfl,by norm_num⟩ ht ht.1) (high_endpoint w)⟩

theorem cos_angle (w : Wedge) {t : ℝ} (ht : t ∈ domain) : cos (angle w t) = cosine w t :=
  cos_arccos (cosine_box w ht).1.le (by linarith [(cosine_box w ht).2])

theorem angle_strict (w : Wedge) : StrictMonoOn (angle w) domain := by
  intro s hs t ht hst
  apply arccos_lt_arccos (cosine_box w ht).1.le (cosine_strict w hs ht hst)
  linarith [(cosine_box w hs).2]

theorem angle_bounds (w : Wedge) {t : ℝ} (ht : t ∈ domain) : π/6 < angle w t ∧ angle w t < π := by
  obtain ⟨lo,hi⟩ := cosine_box w ht
  have cc : 5/6 < cos (π/6) := by
    rw [cos_pi_div_six]; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sqrt_nonneg (3:ℝ)]
  constructor
  · have h := arccos_lt_arccos lo.le (hi.trans_lt cc) (cos_le_one _)
    simpa only [arccos_cos (by linarith [pi_pos] : 0≤π/6) (by linarith [pi_pos] : π/6≤π),angle] using h
  · have h := arccos_lt_arccos (le_rfl : (-1:ℝ)≤ -1) lo (show cosine w t ≤ 1 by linarith)
    simpa only [arccos_neg_one,angle] using h

def fanAngle (ws : List Wedge) (t : ℝ) := (ws.map (fun w => angle w t)).sum

theorem fan_strict (ws : List Wedge) (ne : ws ≠ []) : StrictMonoOn (fanAngle ws) domain := by
  induction ws with
  | nil => exact (ne rfl).elim
  | cons w ws ih =>
    intro x hx y hy lt
    have h := angle_strict w hx hy lt
    cases ws with
    | nil => simpa [fanAngle] using h
    | cons v vs => exact add_lt_add h (ih (List.cons_ne_nil _ _) hx hy lt)

theorem fan_bounds {t : ℝ} (ht : t∈domain) (ws : List Wedge) (ne : ws≠[]) :
    (ws.length:ℝ)*(π/6) < fanAngle ws t ∧ fanAngle ws t < ws.length*π := by
  induction ws with
  | nil => exact (ne rfl).elim
  | cons w ws ih =>
    have ⟨l,h⟩ := angle_bounds w ht
    cases ws with
    | nil => simpa [fanAngle] using And.intro l h
    | cons v vs =>
      obtain ⟨a,b⟩ := ih (List.cons_ne_nil _ _)
      simp only [fanAngle,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
      constructor <;> linarith

theorem fan_size {t : ℝ} (ht : t∈domain) (ws : List Wedge) (closed : fanAngle ws t=2*π) :
    3 ≤ ws.length ∧ ws.length ≤ 11 := by
  have ne : ws≠[] := by rintro rfl; simp [fanAngle] at closed
  obtain ⟨l,h⟩ := fan_bounds ht ws ne
  rw [closed] at l h
  have lower : (2:ℝ) < ws.length := (mul_lt_mul_iff_left₀ pi_pos).mp h
  have upper : (ws.length:ℝ)<12 := (mul_lt_mul_iff_left₀ (show 0<π/6 by linarith [pi_pos])).mp (by linarith)
  have u : ws.length < 12 := by exact_mod_cast upper
  exact ⟨by exact_mod_cast lower,by omega⟩

#print axioms angle_strict
#print axioms angle_bounds
#print axioms fan_size
end
end FreeInventory.Variable
