import E01CenteredUnitCodes
import E01KleinSphereReading

namespace SquareHex.E01Mass.Centered
open Set SquareHex.MaterialMass SquareHex.KleinNearest Census.Geometry Census.Geometry.Orientation
noncomputable section

def delta : ℝ := (5+Real.sqrt 33)/8
def centerTime (t : Fin 4) : ℝ := Real.sqrt (1+(baseNorm t : ℝ)*delta)
def spatialScale : ℝ := Real.sqrt (2*delta/7)
private theorem delta_pos : 0<delta := by unfold delta;positivity
private theorem norm_pos (t : Fin 4) : 0<(baseNorm t:ℝ) := by
  unfold baseNorm;split <;> norm_num
theorem centerTime_pos (t : Fin 4) : 0<centerTime t := by
  apply Real.sqrt_pos.mpr
  have := mul_pos (norm_pos t) delta_pos
  linarith
theorem centerTime_sq (t : Fin 4) : centerTime t ^ 2=1+(baseNorm t:ℝ)*delta := by
  apply Real.sq_sqrt
  linarith [mul_pos (norm_pos t) delta_pos]
private theorem spatialScale_sq : spatialScale^2=2*delta/7 := by
  apply Real.sq_sqrt
  linarith [delta_pos]

def mult (s : ℝ) (u : V) : V := ⟨s*u.x,s*u.y,s*u.z⟩
private theorem dot_mult (s : ℝ) (u : V) : (mult s u).dot (mult s u)=s^2*u.dot u := by
  unfold mult V.dot;dsimp;ring

/-- Orthonormal coordinates for the square lattice or the triangular base lattice
times the perpendicular prism axis. The latter has planar form x²-xy+y². -/
def raw (t : Fin 4) (v : Code) : V :=
  let X:=value (x t v);let Y:=value (y t v);let Z:=value (z t v)
  if t=0 then ⟨X,Y,Z⟩ else ⟨X-Y/2,Real.sqrt 3*Y/2,Z⟩
private theorem raw_norm (t : Fin 4) (v : Code) : (raw t v).dot (raw t v)=value (moment t v) := by
  by_cases h : t=0
  · simp [V.dot,raw,moment,h,pow_two]
  · simp [V.dot,raw,moment,h]
    linear_combination (value (y t v))^2/4 * Real.sq_sqrt (by norm_num : (0:ℝ)≤3)

theorem lorentz_identity {t : Fin 4} {v : Code} (h : residual t v=ofInt 0) :
    (centerTime t * value (total v))^2 -
    7*(mult spatialScale (raw t v)).dot (mult spatialScale (raw t v))=(v.den:ℝ)^2 := by
  have e:=congrArg value h
  simp only [residual,value_add,value_scale,value_sub,value_sq,value_ofInt,value_mul] at e
  have five : value (5,1)=8*delta := by simp [value,delta];ring
  rw [five] at e
  rw [mul_pow,centerTime_sq,dot_mult,raw_norm,spatialScale_sq]
  push_cast at e
  linarith only [e]

def fromUnit (t d : ℝ) (u : V) (ht : 0<t) (hd : 0<d) (unit : t^2-7*u.dot u=d^2) : Point :=
  ⟨mult t⁻¹ u,by
    rw [dot_mult,inv_pow]
    have ht2:=sq_pos_of_pos ht
    have small : 7*u.dot u<t^2 := by linarith only [unit,sq_pos_of_pos hd]
    field_simp [ne_of_gt ht2]
    nlinarith only [small,ht2]⟩

private theorem fromUnit_radius (t d : ℝ) (u : V) (ht hd) (unit) :
    radius (fromUnit t d u ht hd unit)=d/t := by
  have sq:=radius_sq (fromUnit t d u ht hd unit)
  change radius (fromUnit t d u ht hd unit)^2=1-7*(mult t⁻¹ u).dot (mult t⁻¹ u) at sq
  rw [dot_mult,inv_pow] at sq
  have ratio : (d/t)^2=1-7*((t^2)⁻¹*u.dot u) := by
    field_simp [ht.ne'];linarith only [unit]
  have pos:=radius_pos (fromUnit t d u ht hd unit)
  nlinarith only [sq,ratio,pos,div_pos hd ht,
    sq_nonneg (radius (fromUnit t d u ht hd unit) - d/t)]

theorem fromUnit_center (t d : ℝ) (u : V) (ht hd) (unit) :
    pairing origin (fromUnit t d u ht hd unit)=t/d := by
  rw [pairing,fromUnit_radius]
  simp [origin,V.dot,radius,div_div_eq_mul_div]

def placement (k : Key) (i : Id) : Point :=
  if hi : i ∈ material k then
    let v:=code i
    let t:=tag k
    have cert:=unit_codes k i hi
    have hd : 0<(v.den:ℝ) := by exact_mod_cast cert.1
    have hm : 1≤v.mass := by
      have h:=(certified k).2 i hi
      by_cases m : i∈model k
      · rw [if_pos m] at h;exact (on_mass h).ge
      · rw [if_neg m] at h;exact (outside_mass h).le
    have pos : 0<value (total v) := by
      change 1≤value (total v)/(v.den:ℝ) at hm
      have e:=(le_div_iff₀ hd).mp hm;linarith
    fromUnit (centerTime t * value (total v)) v.den (mult spatialScale (raw t v))
      (mul_pos (centerTime_pos t) pos) hd (lorentz_identity cert.2)
  else origin

theorem placement_reading {k : Key} {i : Id} (hi : i∈material k) :
    pairing origin (placement k i)=centerTime (tag k)*(code i).mass := by
  unfold placement;rw [dif_pos hi,fromUnit_center]
  unfold Code.mass value total;ring

/-- The original local E01 coordinates give concrete points of the actual open
Klein ball. In these canonical placements their nearest sites at the origin
are exactly the archived prototype, with no placement or radius hypotheses. -/
theorem nearest_placed (row : Fin 14) (a : Fin 44) :
    let k:=atState row a
    nearest (placement k '' {v | v∈originalList row a}) origin =
      placement k '' {v | v∈model k} := by
  intro k
  have bind:=original_binding row a
  have cert:=classified row a
  have ht:=centerTime_pos (tag k)
  have existsModel : ∃ j,j∈model k := by
    cases hm : model k with
    | nil => have h:=model_inhabited k;rw [hm] at h;contradiction
    | cons hd tl => exact ⟨hd,List.mem_cons_self⟩
  have same {j} (hj : j∈model k) : pairing origin (placement k j)=centerTime (tag k) := by
    rw [placement_reading (cert.1 j hj),((cert.2 j (cert.1 j hj)).2).mpr hj,mul_one]
  ext p;constructor
  · rintro ⟨⟨i,hi,rfl⟩,small⟩
    obtain ⟨j,hj⟩:=existsModel
    have e:=small _ (mem_image_of_mem (placement k) (bind.2 j (cert.1 j hj)))
    have mi:=bind.1 i hi
    rw [same hj,placement_reading mi] at e
    have le : (code i).mass≤1 := (mul_le_mul_iff_right₀ ht).mp (by simpa using e)
    exact ⟨i,(cert.2 i mi).2.mp (le_antisymm le (cert.2 i mi).1),rfl⟩
  · rintro ⟨i,hi,rfl⟩
    refine ⟨mem_image_of_mem _ (bind.2 i (cert.1 i hi)),?_⟩
    rintro _ ⟨j,hj,rfl⟩
    rw [same hi,placement_reading (bind.1 j hj)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (cert.2 j (bind.1 j hj)).1 ht.le

end
end SquareHex.E01Mass.Centered
#print axioms SquareHex.E01Mass.Centered.lorentz_identity
#print axioms SquareHex.E01Mass.Centered.fromUnit_center
#print axioms SquareHex.E01Mass.Centered.placement_reading
#print axioms SquareHex.E01Mass.Centered.nearest_placed
