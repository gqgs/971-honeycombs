import EdgeMidpoints
import MeasuredEdgeCycles

namespace FreeInventory.Variable.Polygon
open Census Census.Geometry Census.Geometry.Orientation Real
noncomputable section

/-- Intrinsic cyclic vertex description. At the physical circumcenter the
directions are equally spaced on the circle, expressed via their full angular
Gram matrix. No midpoint, bisector or vertex angle is part of these data. -/
structure CyclicPolygon (f : FaceLabel) where
  center : Point
  vertex : ℤ → Point
  period : ∀ i, vertex (i+(match f with | .tri=>3 | .quad=>4 | .hex=>6))=vertex i
  radial : ℝ
  nontrivial : 1<radial
  circum : ∀ i, pairing center (vertex i)=radial
  centralGram : ∀ i j, tangentCos center (vertex i) (vertex j)=
    cos (2*π*((j-i:ℤ):ℝ)/sides f)

private theorem iso_cos {r : ℝ} (hr : 1<r) (z : ℝ) :
    triangleCosine r r z=(r^2-z)/(r^2-1) := by
  rw [triangleCosine,←sq (r^2-1),Real.sqrt_sq (by nlinarith),←sq]

theorem CyclicPolygon.chord {f : FaceLabel} (P : CyclicPolygon f) (i j : ℤ) :
    pairing (P.vertex i) (P.vertex j)=
      P.radial^2-(P.radial^2-1)*cos (2*π*((j-i:ℤ):ℝ)/sides f) := by
  have h:=P.centralGram i j
  rw [metric_cosine,P.circum,P.circum,iso_cos P.nontrivial] at h
  have pos:=P.nontrivial
  have t:=(div_eq_iff (by nlinarith : P.radial^2-1≠0)).mp h
  linarith only [t,mul_comm (cos (2*π*((j-i:ℤ):ℝ)/sides f)) (P.radial^2-1)]

private theorem half_pos (f : FaceLabel) : 0<cos (π/sides f) := by
  apply Real.cos_pos_of_mem_Ioo
  cases f <;> norm_num [sides] <;> constructor <;> linarith [Real.pi_pos]

private theorem center_cos {h b c : ℝ} (hh : 1<h) (hb : 1<b) (hc : 0<c)
    (eq : (h*b)^2-h^2=((h*b)^2-1)*c^2) :
    triangleCosine b (h*b) h=c := by
  have hr : 1<h*b := one_lt_mul hh.le hb
  have bp : 0<b^2-1 := by nlinarith
  have rp : 0<(h*b)^2-1 := by nlinarith
  have den:=Real.sqrt_pos.mpr (mul_pos bp rp)
  rw [triangleCosine,div_eq_iff den.ne']
  have num : 0<b*(h*b)-h := by
    have hh' : 0<h := by linarith
    nlinarith only [mul_pos hh' bp]
  apply (sq_eq_sq₀ num.le (mul_pos hc den).le).mp
  rw [mul_pow,Real.sq_sqrt (mul_pos bp rp).le]
  linear_combination (b^2-1)*eq

private theorem parameter_eq (f : FaceLabel) : 4*cos (π/sides f)^2=parameter f := by
  cases f <;> dsimp [sides,parameter]
  · rw [Real.cos_pi_div_three]; norm_num
  · rw [Real.cos_pi_div_four]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  · rw [Real.cos_pi_div_six]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

/-- The measured three-point polygon flag and its bisection at any vertex
follow from the intrinsic regular polygon and one actual side length. -/
noncomputable def CyclicPolygon.faceAt {f : FaceLabel} (P : CyclicPolygon f)
    (i : ℤ) {l : ℝ} (lp : 0<l)
    (side : pairing (P.vertex i) (P.vertex (i+1))=cosh l) :
    FaceAt l f (P.vertex i) (P.vertex (i+1)) (P.vertex (i-1)) := by
  let o:=P.vertex i
  let x:=P.vertex (i+1)
  let y:=P.vertex (i-1)
  let c:=cos (π/sides f)
  let r:=P.radial
  let h:=cosh (l/2)
  let q:=cosh l
  have cp : 0<c := half_pos f
  have rp : 1<r := P.nontrivial
  have hp : 1<h := Real.one_lt_cosh.mpr (by linarith)
  have qp : 1<q := Real.one_lt_cosh.mpr lp.ne'
  have dbl : q=2*h^2-1 := by
    dsimp [q,h]; rw [←show 2*(l/2)=l by ring,Real.cosh_two_mul]
    rw [show 2*(l/2)/2=l/2 by ring]
    linarith only [Real.cosh_sq_sub_sinh_sq (l/2)]
  have trig : cos (2*(π/sides f))=2*c^2-1 := Real.cos_two_mul _
  have one := P.chord i (i+1)
  have minus := P.chord i (i-1)
  have two := P.chord (i+1) (i-1)
  rw [show i+1-i=(1:ℤ) by omega] at one
  rw [show i-1-i=(-1:ℤ) by omega] at minus
  rw [show i-1-(i+1)=(-2:ℤ) by omega] at two
  norm_num only [Int.cast_one,Int.cast_neg,Int.cast_ofNat,mul_one] at one minus two
  rw [show 2*π/sides f=2*(π/sides f) by ring,trig] at one
  rw [show 2*π*(-1)/sides f= -(2*(π/sides f)) by ring,cos_neg,trig] at minus
  rw [show 2*π*(-2)/sides f= -(2*(2*(π/sides f))) by ring,cos_neg,Real.cos_two_mul,trig] at two
  change pairing o x=q at side
  change pairing o x=r^2-(r^2-1)*(2*c^2-1) at one
  change pairing o y=r^2-(r^2-1)*(2*c^2-1) at minus
  change pairing x y=r^2-(r^2-1)*(2*(2*c^2-1)^2-1) at two
  have oy : pairing o y=q := minus.trans (one.symm.trans side)
  rw [side] at one
  have eq : r^2-h^2=(r^2-1)*c^2 := by linarith only [one,dbl]
  have rh : h<r := by nlinarith [mul_pos (show 0<r^2-1 by nlinarith) (sq_pos_of_pos cp)]
  have bpos : 1<r/h := (one_lt_div (by linarith)).mpr rh
  have nonzero : h≠0 := by linarith
  have cancel : h*(r/h)=r := by field_simp
  let m:=midpoint o x
  have root : √(2+2*pairing o x)=2*h := by
    rw [side,dbl,show 2+2*(2*h^2-1)=(2*h)^2 by ring,Real.sqrt_sq (by linarith)]
  have mo : pairing m o=h := by
    rw [show m=midpoint o x by rfl,midpoint_pair,pair_self,pair_sym x o,root,side,dbl]
    field_simp; ring
  have mc : pairing m P.center=r/h := by
    rw [show m=midpoint o x by rfl,midpoint_pair,pair_sym o P.center,pair_sym x P.center]
    rw [show pairing P.center o=r from P.circum i,show pairing P.center x=r from P.circum (i+1),root]; ring
  have co : pairing P.center o=r := P.circum i
  let F : Flag l f := {
    center:=P.center, midpoint:=m, tip:=o, nondegenerate:=mc.symm ▸ bpos,
    halfEdge:=mo, right:=by rw [metric_cosine,mc,mo,co,triangleCosine,div_mul_cancel₀ _ nonzero,sub_self,zero_div],
    central:=by
      rw [metric_cosine,pair_sym P.center m,mc,co,mo]
      have t:=center_cos hp bpos cp (by simpa only [cancel] using eq)
      simpa only [cancel] using t }
  refine ⟨F,rfl,?_⟩
  rw [face_formula lp,metric_cosine,side,oy,iso_cos qp]
  change (q^2-pairing x y)/(q^2-1)=1-parameter f*(1/(1+q))
  rw [two,←parameter_eq f]
  change _=1-(4*c^2)*(1/(1+q))
  field_simp [show q^2-1≠0 by nlinarith,show 1+q≠0 by linarith]
  rw [one]; ring

#print axioms CyclicPolygon.chord
#print axioms CyclicPolygon.faceAt
end
end FreeInventory.Variable.Polygon
