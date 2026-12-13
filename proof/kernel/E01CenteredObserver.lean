import E01CenteredExposed

namespace SquareHex.E01Mass.Centered
open Set SquareHex.MaterialMass SquareHex.KleinNearest Census.Geometry Census.Geometry.Orientation
noncomputable section

/-- The origin and its three lattice neighbors, in axis order for each flag type. -/
def axisId (t j : Fin 4) : Id :=
  if j=0 then 80 else if j=1 then (if t=3 then 72 else 73)
  else if j=2 then (if t=3 ∨ t=2 then 71 else 72)
  else (if t=3 then 73 else if t=2 then 72 else 71)

private def offset (t : Fin 4) : Int := if t=0 then -1 else -2
private def posAt (t j : Fin 4) (d : Nat) : Int :=
  (if d=3 then -1 else offset t) + (if j.val=d then 2 else 0)
set_option maxRecDepth 16384
theorem axes_listed : ∀ k : Key,∀ j : Fin 4,axisId (tag k) j ∈ model k := by decide +kernel
private theorem axes_read : ∀ t j : Fin 4,
    let v:=code (axisId t j)
    total v=ofInt 1 ∧ v.den=1 ∧ x t v=ofInt (posAt t j 1) ∧
    y t v=ofInt (posAt t j 2) ∧ z t v=ofInt (posAt t j 3) := by decide +kernel

def proto (k : Key) : Set Point := placement k '' {v | v∈model k}
theorem model_sub (k : Key) : proto k⊆cloud k := image_mono (fun v hv=>(certified k).1 v hv)
private theorem on_model {k : Key} {p : Point} (hp : p∈proto k) :
    pairing origin p=centerTime (tag k) := by
  obtain ⟨i,hi,rfl⟩:=hp
  change i∈model k at hi
  have hm:=(certified k).1 i hi
  have h:=(certified k).2 i hm;rw [if_pos hi] at h
  rw [placement_reading hm,on_mass h,mul_one]
private theorem off_model {k : Key} {p : Point} (hp : p∈cloud k) (outside : p∉proto k) :
    centerTime (tag k)<pairing origin p := by
  obtain ⟨i,hi,rfl⟩:=hp
  have n : i∉model k := fun h=>outside (mem_image_of_mem _ h)
  have h:=(certified k).2 i hi;rw [if_neg n] at h
  rw [placement_reading hi]
  simpa only [mul_one] using mul_lt_mul_of_pos_left (outside_mass h) (centerTime_pos _)

theorem nearest_subcloud {k : Key} {S : Set Point} (base : proto k⊆S) (cap : S⊆cloud k) :
    nearest S origin=proto k := by
  ext p;constructor
  · rintro ⟨hp,h⟩
    by_contra n
    let i:=axisId (tag k) 0
    have m : placement k i∈proto k := mem_image_of_mem _ (axes_listed k 0)
    exact (off_model (cap hp) n).not_ge ((h _ (base m)).trans_eq (on_model m))
  · intro hi;refine ⟨base hi,?_⟩
    intro q hq;rw [on_model hi]
    by_cases n : q∈proto k
    · exact (on_model n).ge
    · exact (off_model (cap hq) n).le

private def gx (_t : Fin 4) (u : V) := u.x
private def gy (t : Fin 4) (u : V) := if t=0 then u.y else (-u.x+Real.sqrt 3*u.y)/2
private theorem axis_dot (k : Key) (j : Fin 4) (u : V) :
    u.dot (placement k (axisId (tag k) j)).val =
      (spatialScale/centerTime (tag k)) *
      (gx (tag k) u*(posAt (tag k) j 1 : ℝ)+gy (tag k) u*(posAt (tag k) j 2 : ℝ)+
        u.z*(posAt (tag k) j 3 : ℝ)) := by
  have mem:=(certified k).1 _ (axes_listed k j)
  obtain ⟨mass,_,X,Y,Z⟩:=axes_read (tag k) j
  unfold placement;rw [dif_pos mem]
  change u.dot (mult _ (mult spatialScale (raw _ _)))=_
  rw [mass,value_ofInt]
  by_cases h : tag k=0
  · simp only [V.dot,mult,raw,if_pos h,X,Y,Z,value_ofInt,gx,gy,div_eq_mul_inv]
    ring
  · simp [V.dot,mult,raw,X,Y,Z,gx,gy,h,div_eq_mul_inv]
    ring

private theorem equidistant_dot {c p q : Point} (h : pairing c p=pairing c q)
    (rad : pairing origin p=pairing origin q) : c.val.dot p.val=c.val.dot q.val := by
  have ratios : (radius p)⁻¹=(radius q)⁻¹ := by simpa [pairing,origin,V.dot,radius] using rad
  have eq : radius p=radius q := inv_injective ratios
  unfold pairing at h;rw [eq] at h
  have sign : radius c*radius q≠0 := (mul_pos (radius_pos _) (radius_pos _)).ne'
  have n:= (div_left_inj' sign).mp h
  linarith

/-- Among every physical observer, the only one for which all prototype
vertices are nearest is the origin of the centered chart. -/
theorem unique_observer {k : Key} {S : Set Point} {c : Point} (h : proto k⊆nearest S c) : c=origin := by
  let t:=tag k
  let A:=gx t c.val;let B:=gy t c.val;let C:=c.val.z
  let p:Fin 4→Point:=fun j=>placement k (axisId t j)
  have site (j):p j∈proto k:=mem_image_of_mem _ (axes_listed k j)
  have hz (j): A*(posAt t j 1:ℝ)+B*(posAt t j 2:ℝ)+C*(posAt t j 3:ℝ) =
    A*(posAt t 0 1:ℝ)+B*(posAt t 0 2:ℝ)+C*(posAt t 0 3:ℝ) := by
    have eq:=le_antisymm ((h (site j)).2 _ (h (site 0)).1) ((h (site 0)).2 _ (h (site j)).1)
    have e:=equidistant_dot eq ((on_model (site j)).trans (on_model (site 0)).symm)
    change c.val.dot (placement k _).val=c.val.dot (placement k _).val at e
    rw [axis_dot,axis_dot] at e
    have nz : spatialScale/centerTime t≠0 := (div_pos (Real.sqrt_pos.mpr
      (show 0<2*delta/7 by unfold delta;positivity)) (centerTime_pos _)).ne'
    exact mul_left_cancel₀ nz e
  have d1:=hz 1;have d2:=hz 2;have d3:=hz 3
  norm_num [posAt] at d1 d2 d3
  have X : c.val.x=0 := by change A=0;linarith only [d1]
  have Y : B=0 := by linarith only [d2]
  have Z : c.val.z=0 := by change C=0;linarith only [d3]
  have y0 : c.val.y=0 := by
    change gy t c.val=0 at Y
    by_cases same : t=0
    · simpa [gy,same] using Y
    · simp [gy,same,X,show Real.sqrt (3:ℝ)≠0 by positivity] at Y;exact Y
  apply flat_inj
  exact Prod.ext X (Prod.ext y0 Z)

theorem maximal_subcloud {k : Key} {S : Set Point} (base : proto k⊆S) (cap : S⊆cloud k) :
    proto k∈maximalNearest S := by
  refine ⟨⟨origin,(nearest_subcloud base cap).symm⟩,?_⟩
  intro c inc;rw [unique_observer inc,nearest_subcloud base cap]

end
end SquareHex.E01Mass.Centered
#print axioms SquareHex.E01Mass.Centered.axes_listed
#print axioms SquareHex.E01Mass.Centered.nearest_subcloud
#print axioms SquareHex.E01Mass.Centered.unique_observer
#print axioms SquareHex.E01Mass.Centered.maximal_subcloud
