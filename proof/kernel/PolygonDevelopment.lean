import CyclicFaceBodies

namespace FreeInventory.Variable.Polygon
open Census Census.Geometry Census.Geometry.Orientation Census.Projective Real
noncomputable section

def unitLift (p : Point) : R4 := fun j=>hom p.val j/radius p

theorem lift_pair (p q : Point) : Projective.form (unitLift p) (unitLift q)=pairing p q := by
  unfold unitLift; rw [Projective.form_scale,Projective.form_hom]; rfl

private theorem sym_form (u v : R4) : Projective.form u v=Projective.form v u := by
  unfold Projective.form; apply Finset.sum_congr rfl; intro _ _; ring

/-- A null vector in the orthogonal complement of a future unit lift
vanishes. This uses only the strict Klein ball inequality. -/
theorem null_tangent {v : R4} (p : Point) (orth : Projective.form v (unitLift p)=0)
    (null : Projective.form v v=0) : v=0 := by
  let s : V:=⟨v 0,v 1,v 2⟩
  have h : Projective.form v (unitLift p)=
      (v 3-7*s.dot p.val)/radius p := by
    simp [Projective.form,unitLift,Fin.sum_univ_four,weight,hom,four,s,V.dot]; ring
  rw [h,div_eq_zero_iff] at orth
  have time : v 3=7*s.dot p.val := sub_eq_zero.mp (orth.resolve_right (radius_pos _).ne')
  have ns : (v 3)^2=7*s.dot s := by
    simp [Projective.form,Fin.sum_univ_four,weight] at null
    dsimp [s,V.dot]; nlinarith only [null]
  have CS : (s.dot p.val)^2≤s.dot s*p.val.dot p.val := by
    unfold V.dot
    nlinarith only [sq_nonneg (s.x*p.val.y-s.y*p.val.x),
      sq_nonneg (s.x*p.val.z-s.z*p.val.x),sq_nonneg (s.y*p.val.z-s.z*p.val.y)]
  rw [time] at ns
  have zero : s.dot s=0 := by
    by_contra ne
    have non : 0≤s.dot s := by dsimp [V.dot]; nlinarith only [sq_nonneg s.x,sq_nonneg s.y,sq_nonneg s.z]
    nlinarith only [ns,CS,mul_pos (lt_of_le_of_ne non (Ne.symm ne)) (sub_pos.mpr p.property)]
  change (v 0)*(v 0)+(v 1)*(v 1)+(v 2)*(v 2)=0 at zero
  have a : v 0=0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)]
  have b : v 1=0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 2)]
  have c : v 2=0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  have d : v 3=0 := by simpa [s,V.dot,a,b,c] using time
  funext i; fin_cases i <;> assumption

private def diff (k : ℝ) (v : ℤ→R4) (i : ℤ) : R4 :=
  fun j=>v (i+3) j-k*v (i+2) j+k*v (i+1) j-v i j

private theorem pair_diff (z : R4) (k : ℝ) (v : ℤ→R4) (i : ℤ) :
    Projective.form z (diff k v i)=Projective.form z (v (i+3))-k*Projective.form z (v (i+2))+
      k*Projective.form z (v (i+1))-Projective.form z (v i) := by
  unfold Projective.form diff
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _; ring

private theorem cos_rec (a d : ℝ) :
    cos (a+3*d)-(1+2*cos d)*cos (a+2*d)+(1+2*cos d)*cos (a+d)-cos a=0 := by
  have step (x : ℝ) : cos (x+d)+cos (x-d)=2*cos d*cos x := by rw [cos_add,cos_sub]; ring
  have h:=step (a+d)
  have j:=step (a+2*d)
  rw [show a+d+d=a+2*d by ring,add_sub_cancel_right] at h
  rw [show a+2*d+d=a+3*d by ring,show a+2*d-d=a+d by ring] at j
  linarith only [h,j]

def integerStep : FaceLabel→ℤ | .tri=>0 | .quad=>1 | .hex=>2

private theorem step_eq (f : FaceLabel) : (integerStep f:ℝ)=1+2*cos (2*π/sides f) := by
  rw [show 2*π/sides f=2*(π/sides f) by ring,Real.cos_two_mul]
  cases f <;> norm_num [integerStep,sides,cos_pi_div_three,cos_pi_div_four,cos_pi_div_six] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

/-- Three successive vertices determine the next unit Lorentz lift by
an integer recurrence. This holds in arbitrary placement and at any size. -/
theorem CyclicPolygon.next_lift {f : FaceLabel} (P : CyclicPolygon f) (i : ℤ) :
    unitLift (P.vertex (i+3))=(integerStep f:ℝ) • unitLift (P.vertex (i+2))-
      (integerStep f:ℝ) • unitLift (P.vertex (i+1))+unitLift (P.vertex i) := by
  let v (a : ℤ):=unitLift (P.vertex a)
  let k : ℝ:=integerStep f
  let w:=diff k v i
  let d:=2*π/sides f
  have orth_v (j : ℤ) : Projective.form (v j) w=0 := by
    rw [show w=diff k v i from rfl,pair_diff]
    simp only [v,lift_pair,P.chord]
    let a:=2*π*((i:ℝ)-(j:ℝ))/sides f
    have shift (n : ℤ) : 2*π*((i+n-j:ℤ):ℝ)/sides f=a+(n:ℝ)*d := by dsimp [a,d]; push_cast; ring
    rw [shift,shift,shift]; push_cast
    change _=0
    have h:=cos_rec a d
    have ek : k=1+2*cos d := step_eq f
    rw [←ek] at h
    change P.radial^2-(P.radial^2-1)*cos (a+3*d)-k*(P.radial^2-(P.radial^2-1)*cos (a+2*d))+
      k*(P.radial^2-(P.radial^2-1)*cos (a+1*d))-(P.radial^2-(P.radial^2-1)*cos a)=0
    rw [one_mul]
    linear_combination -(P.radial^2-1)*h
  have center : Projective.form (unitLift P.center) w=0 := by
    rw [show w=diff k v i from rfl,pair_diff]; simp only [v,lift_pair,P.circum]; ring
  have eq : w=0:=null_tangent P.center ((sym_form _ _).trans center) (by
    change Projective.form w (diff k v i)=0
    rw [pair_diff]; simp only [sym_form w (v _),orth_v]; ring)
  funext j
  have h:=congrFun eq j
  change v (i+3) j-k*v (i+2) j+k*v (i+1) j-v i j=0 at h
  change v (i+3) j=k*v (i+2) j-k*v (i+1) j+v i j
  linarith only [h]

#print axioms null_tangent
#print axioms CyclicPolygon.next_lift
end
end FreeInventory.Variable.Polygon
