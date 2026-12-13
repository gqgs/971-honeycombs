import WedgeProbe

namespace FreeInventory.Variable
open Real FreeInventory.Dyadic
noncomputable section

structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving DecidableEq, Repr

def Row.entry (r : Row) : Wedge → Nat
  | .t33 => r.a | .u36 => r.b | .u66 => r.c | .v46 => r.d | .v66 => r.e

def Row.size (r : Row) := r.a+r.b+r.c+r.d+r.e

def Row.legal (r : Row) : Bool := decide (3≤r.size ∧ r.size≤11 ∧
  r.b%2=0 ∧ r.d%2=0 ∧ (r.a=0 ∨ 0<r.b ∨ r.a=r.size))

def rows : List Row := (List.range 12).flatMap fun a =>
  (List.range (12-a)).flatMap fun b =>
  (List.range (12-a-b)).flatMap fun c =>
  (List.range (12-a-b-c)).flatMap fun d =>
  ((List.range (12-a-b-c-d)).map fun e => Row.mk a b c d e).filter Row.legal

theorem mem_rows (r : Row) : r∈rows ↔ r.legal=true := by
  obtain ⟨a,b,c,d,e⟩ := r
  simp only [rows,List.mem_flatMap,List.mem_filter,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,h⟩; exact h
  · intro h
    have low := h
    simp only [Row.legal,decide_eq_true_eq,Row.size] at low
    exact ⟨a,by omega,b,by omega,c,by omega,d,by omega,⟨e,by omega,rfl⟩,h⟩

def Row.word (r : Row) := List.replicate r.a Wedge.t33 ++ List.replicate r.b .u36 ++
  List.replicate r.c .u66 ++ List.replicate r.d .v46 ++ List.replicate r.e .v66

def Row.weight (r s : Row) := r.a*s.a + r.b*s.b + r.c*s.c + r.d*s.d + r.e*s.e

def Row.angle (r : Row) (t : ℝ) := fanAngle r.word t

theorem row_angle (r : Row) (t : ℝ) : r.angle t =
    r.a*angle .t33 t + r.b*angle .u36 t + r.c*angle .u66 t + r.d*angle .v46 t + r.e*angle .v66 t := by
  simp [Row.angle,fanAngle,Row.word,List.map_replicate,add_assoc]

theorem row_strict (r : Row) (h : r.legal=true) : StrictMonoOn r.angle domain := by
  apply fan_strict
  intro empty
  have z := congrArg List.length empty
  simp [Row.word] at z
  simp [Row.legal,Row.size] at h
  omega

structure Seed where
  lo : Int
  hi : Int
  k : Nat
  deriving DecidableEq, Repr

structure Sample where
  t : ℚ
  a : Seed
  b : Seed
  c : Seed
  d : Seed
  e : Seed
  deriving DecidableEq, Repr

def Sample.atW (s : Sample) : Wedge → Seed
  | .t33 => s.a | .u36 => s.b | .u66 => s.c | .v46 => s.d | .v66 => s.e

def Sample.checked (s : Sample) := decide (0≤s.t ∧ s.t≤1/2) &&
  [Wedge.t33,.u36,.u66,.v46,.v66].all (fun w => let x := s.atW w; probe w s.t x.lo x.hi x.k)

theorem Sample.inDomain (s : Sample) (ok : s.checked=true) : (s.t:ℝ)∈domain := by
  simp only [Sample.checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  constructor
  · exact_mod_cast ok.1.1
  · have h : (s.t:ℝ) ≤ ((1/2:ℚ):ℝ) := Rat.cast_le.mpr ok.1.2
    norm_num at h
    exact h

theorem Sample.box (s : Sample) (ok : s.checked=true) (w : Wedge) :
    Encloses depth (s.atW w).k (angle w s.t) := by
  have d := s.inDomain ok
  simp only [Sample.checked,Bool.and_eq_true] at ok
  exact probe_sound d (List.all_eq_true.mp ok.2 w (by cases w <;> decide))

def Sample.lower (s : Sample) : Row := ⟨s.a.k,s.b.k,s.c.k,s.d.k,s.e.k⟩
def Sample.upper (s : Sample) : Row := ⟨s.a.k+1,s.b.k+1,s.c.k+1,s.d.k+1,s.e.k+1⟩
abbrev unit : Nat := 2^depth

theorem Sample.weightBox (s : Sample) (ok : s.checked=true) (r : Row) :
    (r.weight s.lower:ℝ)*π ≤ (unit:ℝ)*r.angle s.t ∧
    (unit:ℝ)*r.angle s.t ≤ (r.weight s.upper:ℝ)*π := by
  have one (w : Wedge) (m : Nat) := And.intro
    (mul_le_mul_of_nonneg_left (s.box ok w).2.1 (Nat.cast_nonneg m : (0:ℝ)≤m))
    (mul_le_mul_of_nonneg_left (s.box ok w).2.2 (Nat.cast_nonneg m : (0:ℝ)≤m))
  obtain ⟨l₁,h₁⟩ := one .t33 r.a
  obtain ⟨l₂,h₂⟩ := one .u36 r.b
  obtain ⟨l₃,h₃⟩ := one .u66 r.c
  obtain ⟨l₄,h₄⟩ := one .v46 r.d
  obtain ⟨l₅,h₅⟩ := one .v66 r.e
  simp only [Sample.atW] at *
  rw [row_angle]
  simp only [Row.weight,Sample.lower,Sample.upper,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  constructor <;> linarith only [l₁,l₂,l₃,l₄,l₅,h₁,h₂,h₃,h₄,h₅]

/-- The geometric edge requirement, expressed only through cyclic multiplicities.
Different wedge types may use different witnesses. -/
def FanCompatibility (t : ℝ) := ∀ w, ∃ r : Row, r.legal=true ∧ 0<r.entry w ∧ r.angle t=2*π

#print axioms mem_rows
#print axioms Sample.weightBox
end
end FreeInventory.Variable
