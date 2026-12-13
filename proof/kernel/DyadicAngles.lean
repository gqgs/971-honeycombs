import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Reflected rational enclosures for an angle in [0,π]. Each fold doubles
the angle and reflects it back into [0,π] when needed. All computed quantities
are signed integers. The soundness proof uses only the real double-angle law. -/
namespace FreeInventory.Dyadic
open Real
noncomputable section

def down (s j : Int) := (2*j*j)/s - s
def up (s j : Int) := -((-(2*j*j))/s) - s

def bin (s : Int) : Nat → Int → Int → Option Nat
  | 0, _, _ => some 0
  | n+1, a, b =>
    if 0≤a then bin s n (down s a) (up s b)
    else if b≤0 then (bin s n (down s (-b)) (up s (-a))).map (fun k => 2^(n+1)-1-k)
    else none

def Encloses (n k : Nat) (x : ℝ) :=
  k < 2^n ∧ (k:ℝ)*π ≤ (2:ℝ)^n*x ∧ (2:ℝ)^n*x ≤ ((k:ℝ)+1)*π

private theorem square_box {s a b : Int} {v : ℝ} (hs : 0<s)
    (ha : 0≤a) (l : (a:ℝ) ≤ v*s) (h : v*s ≤ (b:ℝ)) :
    (down s a : ℝ) ≤ (2*v^2-1)*s ∧ (2*v^2-1)*s ≤ (up s b : ℝ) := by
  have sp : (0:ℝ)<s := by exact_mod_cast hs
  have ap : (0:ℝ)≤a := by exact_mod_cast ha
  have ll := mul_self_le_mul_self ap l
  have hh := mul_self_le_mul_self (ap.trans l) h
  have lo : ((2*a*a)/s : Int)*s ≤ 2*a*a := Int.ediv_mul_le _ hs.ne'
  have hi : -((-(2*b*b))/s)*s ≥ 2*b*b := by
    have z := Int.ediv_mul_le (-(2*b*b)) hs.ne'
    rw [neg_mul]; omega
  have lo' : (((2*a*a)/s : Int):ℝ)*s ≤ 2*(a:ℝ)*a := by exact_mod_cast lo
  have hi' : -(((-(2*b*b))/s : Int):ℝ)*s ≥ 2*(b:ℝ)*b := by exact_mod_cast hi
  simp only [down,up,Int.cast_sub,Int.cast_neg]
  constructor
  · apply (le_of_mul_le_mul_right _ sp)
    nlinarith only [lo',ll]
  · apply (le_of_mul_le_mul_right _ sp)
    nlinarith only [hi',hh]

theorem bin_sound (s : Int) (hs : 0<s) (n : Nat) (a b : Int) (x : ℝ)
    (x0 : 0≤x) (xπ : x≤π) (l : (a:ℝ)≤cos x*s) (h : cos x*s≤(b:ℝ))
    {k : Nat} (ok : bin s n a b = some k) : Encloses n k x := by
  induction n generalizing a b x k with
  | zero =>
    simp [bin] at ok
    subst k
    simpa [Encloses] using And.intro x0 xπ
  | succ n ih =>
    have sp : (0:ℝ)<s := by exact_mod_cast hs
    have mid : π/2 ∈ Set.Icc (0:ℝ) π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have xx : x ∈ Set.Icc (0:ℝ) π := ⟨x0,xπ⟩
    by_cases left : 0≤a
    · rw [bin,if_pos left] at ok
      have sign : 0≤cos x := by
        have z : 0≤cos x*s := le_trans (by exact_mod_cast left) l
        exact nonneg_of_mul_nonneg_left z sp
      have half : x≤π/2 := (strictAntiOn_cos.le_iff_ge mid xx).mp (by simpa using sign)
      obtain ⟨l',h'⟩ := square_box hs left l h
      rw [←cos_two_mul] at l' h'
      obtain ⟨bound,lower,upper⟩ := ih _ _ (2*x) (by linarith) (by linarith) l' h' ok
      refine ⟨by omega,?_,?_⟩ <;> rw [pow_succ] <;> linarith
    · by_cases right : b≤0
      · rw [bin,if_neg left,if_pos right] at ok
        cases row : bin s n (down s (-b)) (up s (-a)) with
        | none => simp [row] at ok
        | some j =>
          simp [row] at ok
          subst k
          have sign : cos x≤0 := by
            have z : cos x*s≤0 := le_trans h (by exact_mod_cast right)
            exact nonpos_of_mul_nonpos_left z sp
          have half : π/2≤x := (strictAntiOn_cos.le_iff_ge xx mid).mp (by simpa using sign)
          have lneg : ((-b:Int):ℝ)≤(-cos x)*s := by push_cast; linarith
          have hneg : (-cos x)*s≤((-a:Int):ℝ) := by push_cast; linarith
          obtain ⟨l',h'⟩ := square_box hs (by omega : 0≤ -b) lneg hneg
          have eq : cos (2*π-2*x)=2*(-cos x)^2-1 := by rw [cos_two_pi_sub,cos_two_mul]; ring
          rw [←eq] at l' h'
          obtain ⟨bound,lower,upper⟩ := ih _ _ (2*π-2*x) (by linarith) (by linarith [pi_pos]) l' h' row
          have nz : 0 < (2:Nat)^n := by positivity
          have sub : j ≤ 2^(n+1)-1 := by rw [pow_succ]; omega
          refine ⟨by rw [pow_succ] at *; omega,?_,?_⟩ <;>
            rw [Nat.cast_sub sub,Nat.cast_sub (by rw [pow_succ]; omega : 1≤2^(n+1))] <;>
            push_cast <;> rw [pow_succ] <;> nlinarith only [lower,upper]
      · simp [bin,left,right] at ok

#print axioms bin_sound
end
end FreeInventory.Dyadic
