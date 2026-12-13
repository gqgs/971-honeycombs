import KleinPhysicalMetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Exact distance and tangent identities for an arbitrary positive edge
length. A polygon flag uses three actual points in the released Klein ball:
center, side midpoint, and side endpoint. -/
namespace FreeInventory.Variable.Polygon
open Census Census.Geometry Census.Geometry.Orientation Klein.Metric Real
noncomputable section

def triangleCosine (x y z : ℝ) := (x*y-z)/√((x^2-1)*(y^2-1))

def tangentCos (o x y : Point) :=
  let u := edgeDir o x
  let v := edgeDir o y
  form o u v/√(form o u u*form o v v)

private theorem paired_self (x : Point) : pairing x x=1 := by
  rw [pairing,←sq,radius_sq,div_self (sub_pos.mpr x.property).ne']

private theorem paired_comm (x y : Point) : pairing x y=pairing y x := by
  dsimp [pairing,V.dot]; ring_nf

/-- Tangent-angle cosine from the three actual Lorentz pairings. Scaling
each endpoint direction does not change its angle. -/
theorem metric_cosine (o x y : Point) :
    tangentCos o x y=triangleCosine (pairing o x) (pairing o y) (pairing x y) := by
  unfold tangentCos triangleCosine
  simp only [edge_pair,paired_self,←sq]
  rw [show ((pairing o x)^2-1)/63*(((pairing o y)^2-1)/63)=
      (((pairing o x)^2-1)*((pairing o y)^2-1))/(63^2) by ring,
      Real.sqrt_div' _ (by norm_num),Real.sqrt_sq (by norm_num : (0:ℝ)≤63)]
  ring

private theorem square {x y : ℝ} (hx : 1<x) (hy : 1<y) (z : ℝ) :
    (triangleCosine x y z)^2=(x*y-z)^2/((x^2-1)*(y^2-1)) := by
  rw [triangleCosine,div_pow,Real.sq_sqrt (mul_nonneg (by nlinarith) (by nlinarith))]

private theorem right_square {a b : ℝ} (ha : 1<a) (hb : 1<b) :
    (triangleCosine b (a*b) a)^2+a^2*(triangleCosine a (a*b) b)^2=a^2 := by
  have ab : 1<a*b := one_lt_mul ha.le hb
  rw [square hb ab,square ha ab]
  generalize eq : a*b=c at ab ⊢
  field_simp [show b^2-1≠0 by nlinarith,show a^2-1≠0 by nlinarith,show c^2-1≠0 by nlinarith]
  all_goals rw [←eq] <;> ring

def sides : FaceLabel→ℝ | .tri=>3 | .quad=>4 | .hex=>6
def parameter : FaceLabel→ℝ | .tri=>1 | .quad=>2 | .hex=>3

private theorem polygon_factor (f : FaceLabel) : 4*(Real.cos (π/sides f))^2=parameter f := by
  cases f <;> dsimp [sides,parameter]
  · rw [Real.cos_pi_div_three]; norm_num
  · rw [Real.cos_pi_div_four]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  · rw [Real.cos_pi_div_six]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

structure Flag (length : ℝ) (f : FaceLabel) where
  center : Point
  midpoint : Point
  tip : Point
  nondegenerate : 1<pairing midpoint center
  halfEdge : pairing midpoint tip=Real.cosh (length/2)
  right : tangentCos midpoint center tip=0
  central : tangentCos center midpoint tip=Real.cos (π/sides f)

/-- Cosine of twice the angle at the endpoint of the regular face flag. -/
def faceCos {l : ℝ} {f : FaceLabel} (F : Flag l f) := 2*(tangentCos F.tip F.midpoint F.center)^2-1

theorem face_formula {l : ℝ} (lp : 0<l) {f : FaceLabel} (F : Flag l f) :
    faceCos F=1-parameter f*(1/(1+Real.cosh l)) := by
  let a:=pairing F.midpoint F.tip
  let b:=pairing F.midpoint F.center
  have ha : 1<a := by change 1<pairing F.midpoint F.tip; rw [F.halfEdge]; exact Real.one_lt_cosh.mpr (by linarith)
  have hb : 1<b := F.nondegenerate
  have c : pairing F.center F.tip=a*b := by
    have right := F.right
    rw [metric_cosine,triangleCosine] at right
    have den : 0<√((b^2-1)*(a^2-1)) := Real.sqrt_pos.mpr (mul_pos (by nlinarith) (by nlinarith))
    change (b*a-pairing F.center F.tip)/_ = 0 at right
    have eq := (div_eq_zero_iff.mp right).resolve_right den.ne'
    linarith only [eq,mul_comm a b]
  have cent := F.central
  rw [metric_cosine,paired_comm F.center F.midpoint,c] at cent
  change triangleCosine b (a*b) a = _ at cent
  have tip : tangentCos F.tip F.midpoint F.center=triangleCosine a (a*b) b := by
    rw [metric_cosine,paired_comm F.tip F.midpoint,paired_comm F.tip F.center,c]
  have eq := right_square ha hb
  rw [cent] at eq
  have double : 1+Real.cosh l=2*a^2 := by
    change _=2*(pairing F.midpoint F.tip)^2; rw [F.halfEdge]
    have h := Real.cosh_two_mul (l/2)
    rw [show 2*(l/2)=l by ring] at h
    nlinarith only [h,Real.cosh_sq_sub_sinh_sq (l/2)]
  rw [faceCos,tip,double]
  have p := polygon_factor f
  field_simp [show a≠0 by linarith]
  nlinarith only [eq,p]

#print axioms metric_cosine
#print axioms face_formula
end
end FreeInventory.Variable.Polygon
