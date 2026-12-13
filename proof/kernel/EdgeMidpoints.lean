import RegularPolygonFlags

namespace FreeInventory.Variable.Polygon
open Census Census.Geometry Census.Geometry.Orientation Real
noncomputable section

theorem pair_self (p : Point) : pairing p p=1 := by
  rw [pairing,←sq,radius_sq,div_self (sub_pos.mpr p.property).ne']

theorem pair_sym (p z : Point) : pairing p z=pairing z p := by
  dsimp [pairing,V.dot]; ring_nf

private def mix (a b : ℝ) (u v : V) : V :=
  ⟨a*u.x+b*v.x,a*u.y+b*v.y,a*u.z+b*v.z⟩

private theorem dot_left (a b : ℝ) (u v w : V) :
    (mix a b u v).dot w = a*u.dot w+b*v.dot w := by dsimp [mix,V.dot]; ring

private theorem dot_right (a b : ℝ) (u v w : V) :
    w.dot (mix a b u v) = a*w.dot u+b*w.dot v := by dsimp [mix,V.dot]; ring

private def bary (p x : Point) : V := mix (radius x/(radius p+radius x))
  (radius p/(radius p+radius x)) p.val x.val

private theorem polar_eq (p z : Point) :
    1-7*p.val.dot z.val=pairing p z*(radius p*radius z) :=
  (div_mul_cancel₀ _ (mul_pos (radius_pos p) (radius_pos z)).ne').symm

private theorem bary_norm (p x : Point) :
    (1-7*(bary p x).dot (bary p x))*(radius p+radius x)^2=
      (radius p*radius x)^2*(2+2*pairing p x) := by
  rw [bary,dot_left,dot_right,dot_right]
  have h := polar_eq p x
  have k := polar_eq x p
  rw [pair_sym x p] at k
  field_simp [(add_pos (radius_pos p) (radius_pos x)).ne']
  linear_combination (radius x)^2*(radius_sq p).symm +
    (radius p)^2*(radius_sq x).symm + radius p*radius x*(h+k)

private theorem pair_pos (p x : Point) : 0<pairing p x :=
  div_pos (ChamberNearest.Klein.mixedPositive p x) (mul_pos (radius_pos p) (radius_pos x))

/-- Projectivize the sum of the two unit future Lorentz lifts. -/
def midpoint (p x : Point) : Point :=
  ⟨bary p x,by
    have h:=bary_norm p x
    have pos:=pair_pos p x
    have r:=radius_pos p
    have s:=radius_pos x
    have H : 0<(1-7*(bary p x).dot (bary p x))*(radius p+radius x)^2 := by
      rw [h]; positivity
    exact sub_pos.mp ((mul_pos_iff_of_pos_right (sq_pos_of_pos (add_pos r s))).mp H)⟩

private theorem midpoint_radius (p x : Point) :
    radius (midpoint p x)*(radius p+radius x)=radius p*radius x*√(2+2*pairing p x) := by
  have pos:=pair_pos p x
  have r:=radius_pos p
  have s:=radius_pos x
  have m:=radius_pos (midpoint p x)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,radius_sq,Real.sq_sqrt (by positivity)]
  exact bary_norm p x

/-- The midpoint identity tests against every physical point of the ball. -/
theorem midpoint_pair (p x z : Point) :
    pairing (midpoint p x) z = (pairing p z+pairing x z)/√(2+2*pairing p x) := by
  have pos:=pair_pos p x
  have eq:=midpoint_radius p x
  have d:=add_pos (radius_pos p) (radius_pos x)
  have den:=mul_pos (radius_pos (midpoint p x)) (radius_pos z)
  have sqp : 0<√(2+2*pairing p x) := Real.sqrt_pos.mpr (by linarith)
  rw [eq_div_iff sqp.ne',pairing,div_mul_eq_mul_div,div_eq_iff den.ne']
  apply (mul_left_cancel₀ d.ne')
  change (radius p+radius x)*((1-7*(bary p x).dot z.val)*_) = _
  rw [bary,dot_left]
  have h:=polar_eq p z
  have k:=polar_eq x z
  generalize √(2+2*pairing p x)=t at eq ⊢
  field_simp [d.ne']
  linear_combination (radius x*t)*h +
    (radius p*t)*k -
    ((pairing p z+pairing x z)*radius z)*eq

#print axioms midpoint_pair
end
end FreeInventory.Variable.Polygon
