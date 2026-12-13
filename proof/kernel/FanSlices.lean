import FanRows

namespace FreeInventory.Variable
open Real
noncomputable section

def bankCheck (bank : List Row) (l u : Sample) (w : Wedge) (left right : List Row) : Bool :=
  bank.all fun r => decide (r.entry w=0 ∨ 2*unit<r.weight l.lower ∨ r.weight u.upper<2*unit ∨ r∈left ∨ r∈right)

def BankFans (bank : List Row) (t : ℝ) := ∀ w, ∃ r∈bank, 0<r.entry w ∧ r.angle t=2*π

theorem exclude_bank {bank : List Row} (strict : ∀ r∈bank, StrictMonoOn r.angle domain) {l u : Sample} (lc : l.checked=true) (uc : u.checked=true) {w : Wedge}
    {left right : List Row} (check : bankCheck bank l u w left right = true)
    {t : ℝ} (lo : (l.t:ℝ)≤t) (hi : t≤(u.t:ℝ))
    (lx : ∀ r∈left, r.angle l.t = 2*π ∧ (l.t:ℝ)<t)
    (rx : ∀ r∈right, r.angle u.t = 2*π ∧ t<(u.t:ℝ)) : ¬BankFans bank t := by
  intro fans
  obtain ⟨r,legal,used,closed⟩ := fans w
  have ld := l.inDomain lc
  have ud := u.inDomain uc
  have td : t∈domain := ⟨ld.1.trans lo,hi.trans ud.2⟩
  have mono := strict r legal
  obtain ⟨b₁,_⟩ := l.weightBox lc r
  obtain ⟨_,b₂⟩ := u.weightBox uc r
  have p : (0:ℝ)≤unit := Nat.cast_nonneg _
  have A := b₁.trans (mul_le_mul_of_nonneg_left (mono.monotoneOn ld td lo) p)
  have B := (mul_le_mul_of_nonneg_left (mono.monotoneOn td ud hi) p).trans b₂
  rw [closed] at A B
  have ma : (r.weight l.lower:ℝ) ≤ 2*(unit:ℝ) := (mul_le_mul_iff_left₀ pi_pos).mp (by linarith only [A])
  have mb : 2*(unit:ℝ) ≤ (r.weight u.upper:ℝ) := (mul_le_mul_iff_left₀ pi_pos).mp (by linarith only [B])
  have na : r.weight l.lower ≤ 2*unit := by exact_mod_cast ma
  have nb : 2*unit ≤ r.weight u.upper := by exact_mod_cast mb
  have test := of_decide_eq_true (List.all_eq_true.mp check r legal)
  rcases test with z|tooBig|tooSmall|ex|ex
  · omega
  · omega
  · omega
  · obtain ⟨eq,lt⟩ := lx r ex
    have h := mono ld td lt
    linarith only [h,eq,closed]
  · obtain ⟨eq,lt⟩ := rx r ex
    have h := mono td ud lt
    linarith only [h,eq,closed]

def checkedSlice (l u : Sample) (w : Wedge) (left right : List Row) : Bool :=
  bankCheck rows l u w left right

theorem exclude_slice {l u : Sample} (lc : l.checked=true) (uc : u.checked=true) {w : Wedge}
    {left right : List Row} (check : checkedSlice l u w left right = true)
    {t : ℝ} (lo : (l.t:ℝ)≤t) (hi : t≤(u.t:ℝ))
    (lx : ∀ r∈left, r.angle l.t = 2*π ∧ (l.t:ℝ)<t)
    (rx : ∀ r∈right, r.angle u.t = 2*π ∧ t<(u.t:ℝ)) : ¬FanCompatibility t := by
  intro fans
  apply exclude_bank (fun r hr => row_strict r ((mem_rows r).mp hr)) lc uc check lo hi lx rx
  intro v
  obtain ⟨r,leg,used,closed⟩ := fans v
  exact ⟨r,(mem_rows r).mpr leg,used,closed⟩

theorem closes_of_zero_sine (s : Sample) (ok : s.checked=true) (r : Row)
    (narrow : unit < r.weight s.lower ∧ r.weight s.upper < 3*unit)
    (sine : sin (r.angle s.t) = 0) : r.angle s.t = 2*π := by
  obtain ⟨l,h⟩ := s.weightBox ok r
  have L : (unit:ℝ)<(r.weight s.lower:ℝ) := by exact_mod_cast narrow.1
  have H : (r.weight s.upper:ℝ)<3*(unit:ℝ) := by exact_mod_cast narrow.2
  have LL := (mul_lt_mul_of_pos_right L pi_pos).trans_le l
  have HH := h.trans_lt (mul_lt_mul_of_pos_right H pi_pos)
  have p : (0:ℝ)<unit := by norm_num [unit,depth]
  have low : π<r.angle s.t := (mul_lt_mul_iff_right₀ p).mp LL
  have high : r.angle s.t<3*π := (mul_lt_mul_iff_right₀ p).mp (by linarith only [HH])
  obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp sine
  rw [←hn] at low high
  have a : (1:ℝ)<n := (mul_lt_mul_iff_left₀ pi_pos).mp (by simpa using low)
  have b : (n:ℝ)<3 := (mul_lt_mul_iff_left₀ pi_pos).mp high
  have a' : (1:Int)<n := by exact_mod_cast a
  have b' : n<(3:Int) := by exact_mod_cast b
  have eq : n=2 := by omega
  simpa [eq] using hn.symm

/-- Coordinates of a rotation, up to a strictly positive common factor. -/
def Rotation (θ x y : ℝ) := ∃ m>0, x=m*cos θ ∧ y=m*sin θ

theorem rotation_add {s t x y u v X Y : ℝ} (h : Rotation s x y) (j : Rotation t u v)
    (hx : X=x*u-y*v) (hy : Y=x*v+y*u) : Rotation (s+t) X Y := by
  obtain ⟨a,ap,r,i⟩ := h
  obtain ⟨b,bp,r',i'⟩ := j
  refine ⟨a*b,mul_pos ap bp,?_,?_⟩
  · rw [hx,r,i,r',i',cos_add]; ring
  · rw [hy,r,i,r',i',sin_add]; ring

theorem zero_of_rotation {s x : ℝ} (h : Rotation s x 0) : sin s = 0 := by
  obtain ⟨_,pos,_,eq⟩ := h
  exact (mul_eq_zero.mp eq.symm).resolve_left pos.ne'

theorem coord_rotation (w : Wedge) (t : ℚ) (ht : (t:ℝ)∈domain) (k x y : ℝ)
    (kp : 0<k) (yp : 0<y) (dp : 0<(qd w t:ℝ))
    (re : x=k*(qp w t:ℝ)) (im : y^2=k^2*((qd w t:ℝ)-(qp w t:ℝ)^2)) :
    Rotation (angle w t) x y := by
  let m := k*√(qd w t:ℝ)
  have mp : 0<m := mul_pos kp (sqrt_pos_of_pos dp)
  have A : x=m*cos (angle w t) := by
    rw [cos_angle w ht,rational_cos,re]
    dsimp [m]
    field_simp [(sqrt_pos_of_pos dp).ne']
  have yy := angle_bounds w ht
  have spos := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos] : 0<angle w t) yy.2
  have c : m^2=k^2*(qd w t:ℝ) := by dsimp [m]; rw [mul_pow,sq_sqrt dp.le]
  have eq : y^2=(m*sin (angle w t))^2 := by
    have sum := sin_sq_add_cos_sq (angle w t)
    have extra := congrArg (fun z : ℝ => m^2*z) sum
    have AA := congrArg (fun z : ℝ => z^2) A
    change x^2=(m*cos (angle w t))^2 at AA
    rw [re,mul_pow,mul_pow] at AA
    dsimp at extra
    rw [mul_pow]
    nlinarith only [AA,extra,im,c]
  exact ⟨m,mp,A,(sq_eq_sq₀ yp.le (mul_pos mp spos).le).mp eq⟩

#print axioms exclude_slice
#print axioms coord_rotation
end
end FreeInventory.Variable
