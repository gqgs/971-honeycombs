import MixedFlagMoves
import NativeArchiveContacts
import NativeMotionLifts

/-! Interpretation of the two quadratic integer tables in physical centered
cube and hex-prism frames. Coordinates use the four adjacent unit sites. -/
namespace SquareHex.MixedMoves
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open SquareHex.RootCodes SquareHex.NativeSites SquareHex.NativeWall
open FreeInventory.Variable.Polygon
noncomputable section

def rad (b : Bool) : ℤ := if b then 33 else 21
def den (b : Bool) : ℤ := if b then 2 else 4
def zval (b : Bool) (x : Z) : ℝ := x.1+x.2*Real.sqrt (rad b)
def zmul (b : Bool) (x y : Z) : Z := (x.1*y.1+rad b*x.2*y.2,x.1*y.2+x.2*y.1)
def zscale (n : ℤ) (x : Z) : Z := (n*x.1,n*x.2)
def zsum (f : I4 → Z) := f 0+f 1+f 2+f 3
def zdot (b : Bool) (x y : Col) := zsum (fun j => zmul b (x j) (y j))
def gramMul (b : Bool) (g : Mat) (c : Col) : Col := fun i => zdot b (g i) c
def reads (b : Bool) := if b then longMove else shortMove
def dual (b : Bool) := if b then longDual else shortDual
def length (b : Bool) : ℝ := (7+Real.sqrt (rad b))/(den b:ℝ)
def shape (t : I4) : Shape := if t=0 then .cube else .prism
def siteCode (t : I4) : I4 → SquareHex.RootCodes.Z3 :=
  if t=0 then ![(-1,-1,-1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
  else if t=1 then loopCodes false
  else if t=2 then ![(-2,-2,-1),(0,-2,-1),(-2,-2,1),(-2,0,-1)]
  else ![(-2,-2,-1),(-2,-2,1),(0,-2,-1),(-2,0,-1)]
private theorem valid_code : ∀ t i, siteCode t i∈modelVertices (shape t) := by decide

def site (b : Bool) (t i : I4) := prototypePoint (shape t) (length b) ⟨siteCode t i,valid_code t i⟩
def frame (b : Bool) (t i : I4) := unitLift (site b t i)
def gnum (b : Bool) (t i j : I4) : Z :=
  let v := siteCode t i-siteCode t j
  let n := ip (gram (shape t)) v v
  (8*den b+(7-den b)*n,n)

private theorem sqrtBound (b : Bool) : 4<Real.sqrt (rad b) := by
  apply Real.lt_sqrt_of_sq_lt
  cases b <;> norm_num [rad]
private theorem positiveDen (b : Bool) : 0<(den b:ℝ) := by cases b <;> norm_num [den]
theorem edge_positive (b : Bool) : 1<length b := by
  apply (lt_div_iff₀ (positiveDen b)).mpr
  have h := sqrtBound b
  cases b <;> norm_num [rad,den] at * <;> linarith
theorem zval_scale (b : Bool) (n : ℤ) (x : Z) :
    zval b (zscale n x)=n*zval b x := by simp [zval,zscale]; ring
private theorem zval_mul (b : Bool) (x y : Z) :
    zval b (zmul b x y)=zval b x*zval b y := by
  have sq := Real.sq_sqrt (show (0:ℝ)≤rad b by cases b <;> norm_num [rad])
  simp [zval,zmul]; linear_combination -(x.2:ℝ)*y.2*sq
private theorem zval_sum (b : Bool) (x : Col) : zval b (zsum x)=∑ i,zval b (x i) := by
  simp [zval,zsum,Fin.sum_univ_four]; ring
theorem zval_dot (b : Bool) (x y : Col) :
    zval b (zdot b x y)=∑ i,zval b (x i)*zval b (y i) := by simp [zdot,zval_sum,zval_mul]

theorem measured_gram (b : Bool) (t i j : I4) :
    zval b (gnum b t i j)=(8*(den b:ℝ))*lor (frame b t i) (frame b t j) := by
  change _=(8*(den b:ℝ))*Projective.form (unitLift _) (unitLift _)
  rw [lift_pair]
  unfold site
  rw [prototype_metric (edge_positive b)]
  simp [zval,gnum,length]
  field_simp [(positiveDen b).ne']; ring

private abbrev gramTest (b : Bool) (e : Fin 22) (i j : I4) : Prop :=
  let m := reads b e
  zdot b (m.cols i) (gramMul b (gnum b m.src) (m.cols j))=zscale (m.den*m.den) (gnum b m.dst i j)
private abbrev dualTest (b : Bool) (t i j : I4) : Prop :=
  let q := dual b t
  zdot b (gnum b t i) (q.2 j)=(if i=j then q.1 else 0,0)
private abbrev timeTest (b : Bool) (e : Fin 22) (i : I4) : Prop :=
  let n := zsum ((reads b e).cols i)
  0≤n.2 ∧ 0<n.1+4*n.2
private abbrev inverseTest (b : Bool) (e : Fin 22) (i j : I4) : Prop :=
  let m := reads b e
  let n := reads b (reverseMove e)
  zdot b (fun k => m.cols k i) (n.cols j)=(if i=j then m.den*n.den else 0,0)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
private theorem tables_gram : ∀ b e i j, gramTest b e i j := by
  intro b e; cases b <;> fin_cases e <;> decide +revert
private theorem tables_dual : ∀ b t i j, dualTest b t i j := by
  intro b t; cases b <;> fin_cases t <;> decide +revert
private theorem tables_inverse : ∀ b e i j, inverseTest b e i j := by
  intro b e; cases b <;> fin_cases e <;> decide +revert
private theorem tables_time : ∀ b e i, timeTest b e i := by decide
theorem tables_den : (∀ b e, 0<(reads b e).den) ∧ (∀ b t, 0<(dual b t).1) := by decide
private theorem reverse_tags : ∀ b e, (reads b (reverseMove e)).src=(reads b e).dst ∧
    (reads b (reverseMove e)).dst=(reads b e).src := by decide

def combine (c : I4→ℝ) (u : I4→R4) := ∑ i,c i • u i
private theorem lor_right (u : R4) (c : I4→ℝ) (v : I4→R4) :
    lor u (combine c v)=∑ i,c i*lor u (v i) := by simp [combine,map_sum]
private theorem lor_left (u : I4→R4) (c : I4→ℝ) (v : R4) :
    lor (combine c u) v=∑ i,c i*lor (u i) v := by
  rw [lor_comm,lor_right]; exact Finset.sum_congr rfl (fun i _=>by rw [lor_comm])
def coeff (b : Bool) (e : Fin 22) (i j : I4) := zval b ((reads b e).cols j i)/(reads b e).den
def moved (b : Bool) (e : Fin 22) (j : I4) :=
  combine (fun i=>coeff b e i j) (frame b (reads b e).src)

private theorem pair_move (b : Bool) (e : Fin 22) (i j : I4) :
    lor (moved b e i) (moved b e j)=lor (frame b (reads b e).dst i) (frame b (reads b e).dst j) := by
  have h := congrArg (zval b) (tables_gram b e i j)
  simp only [zval_dot,gramMul,zval_scale,Int.cast_mul,measured_gram] at h
  simp only [moved,lor_left,lor_right,coeff]
  have nz : ((reads b e).den:ℝ)≠0 := by exact_mod_cast (tables_den.1 b e).ne'
  have unit := (positiveDen b).ne'
  let m := reads b e
  have raw :
      (∑ a,zval b (m.cols i a)*∑ c,zval b (m.cols j c)*lor (frame b m.src a) (frame b m.src c))=
      (m.den:ℝ)*m.den*lor (frame b m.dst i) (frame b m.dst j) := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (8:ℝ)≠0) unit)
    simp only [m,Fin.sum_univ_four] at h ⊢
    linear_combination h
  simp only [m,Fin.sum_univ_four] at raw ⊢
  field_simp [nz]
  linear_combination raw

private theorem time_move (b : Bool) (e : Fin 22) (j : I4) : 0<moved b e j 3 := by
  let m := reads b e
  let v := zsum (m.cols j)
  have h := tables_time b e j
  have bounds : (0:ℝ)≤v.2 ∧ 0<(v.1:ℝ)+4*v.2 := by
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have pos : 0<zval b v := by
    change 0<(v.1:ℝ)+v.2*Real.sqrt (rad b)
    nlinarith only [bounds.2,mul_nonneg bounds.1 (sub_nonneg.mpr (sqrtBound b).le)]
  have t0 : 0<commonTime (shape m.src) (length b) := by
    apply Real.sqrt_pos.mpr
    have hn : 0≤(normCode (shape m.src):ℝ) := by cases shape m.src <;> norm_num [normCode]
    positivity
  have scale : 0<(m.den:ℝ) := by exact_mod_cast tables_den.1 b e
  have eq : moved b e j 3=zval b v/m.den * commonTime (shape m.src) (length b) := by
    simp [moved,combine,coeff,frame,site,prototype_lift,prototypeLift,four,v,m,zval_sum,
      Fin.sum_univ_four]; ring
  rw [eq]; exact mul_pos (div_pos pos scale) t0

/-- At every registered step, the target's four actual centered sites are
carried to the stated linear combinations of the source's unit sites by one
ambient hyperbolic isometry. There is no preassigned motion or seam point. -/
theorem transition_exists (b : Bool) (e : Fin 22) : ∃ g : Motion, ∀ j,
    unitLift (g.toEquiv (site b (reads b e).dst j))=moved b e j := by
  have p (j) : physicalLift (moved b e j) := by
    apply of_time _ _ (time_move b e j)
    rw [pair_move]
    change Projective.form (unitLift _) (unitLift _)=1
    rw [lift_pair,pair_self]
  let pts j := (p j).choose
  have atPt (j) : moved b e j=unitLift (pts j) := (p j).choose_spec
  obtain ⟨g,hg⟩ := finite_congruence (site b (reads b e).dst) pts (fun i j=>by
    rw [←lift_pair,←lift_pair,←atPt,←atPt]; exact (pair_move b e i j).symm)
  exact ⟨g,fun j=>by rw [hg,atPt]⟩

private def dualVector (b : Bool) (t j : I4) :=
  combine (fun i=>zval b ((dual b t).2 j i)) (frame b t)

private theorem dual_eval (b : Bool) (t i j : I4) :
    8*(den b:ℝ)*lor (frame b t i) (dualVector b t j) =
      if i=j then ((dual b t).1:ℝ) else 0 := by
  have h := congrArg (zval b) (tables_dual b t i j)
  rw [zval_dot] at h
  rw [dualVector,lor_right,Finset.mul_sum]
  calc _ = ∑ k,zval b (gnum b t i k)*zval b ((dual b t).2 j k) := by
         apply Finset.sum_congr rfl
         intro k _
         rw [measured_gram]; ring
       _ = _ := by rw [h]; split_ifs <;> simp_all [zval]

theorem frame_spans (b : Bool) (t : I4) :
    Submodule.span ℝ (range (frame b t))=⊤ := by
  have li : LinearIndependent ℝ (frame b t) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    change combine c (frame b t)=0 at hc
    have z : c j*((dual b t).1:ℝ)=0 := calc
      _ = ∑ i,c i*(if i=j then ((dual b t).1:ℝ) else 0) := by simp [mul_ite]
      _ = 8*(den b:ℝ)*lor (combine c (frame b t)) (dualVector b t j) := by
        rw [lor_left,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [←dual_eval b t i j]; ring
      _ = 0 := by rw [hc,lor_comm,map_zero,mul_zero]
    exact (mul_eq_zero.mp z).resolve_right (by exact_mod_cast (tables_den.2 b t).ne')
  exact li.span_eq_top_of_card_eq_finrank' (by simp)

theorem motion_ext (b : Bool) (t : I4) (g h : Motion)
    (eq : ∀ i,unitLift (g.toEquiv (site b t i))=unitLift (h.toEquiv (site b t i))) :
    g.toEquiv=h.toEquiv := by
  have lin : motionLift g=motionLift h := by
    apply LinearMap.ext_on_range (frame_spans b t)
    intro i; exact (motion_lift g _).trans ((eq i).trans (motion_lift h _).symm)
  apply Equiv.ext
  intro p
  exact inject_lift (by rw [←motion_lift,←motion_lift,lin])

def motion (b : Bool) (e : Fin 22) := (transition_exists b e).choose
theorem motion_columns (b : Bool) (e : Fin 22) (j : I4) :
    unitLift ((motion b e).toEquiv (site b (reads b e).dst j))=moved b e j :=
  (transition_exists b e).choose_spec j

/-- The archive's short source tag and typed side determine the measured
cross-frame observations used in synchronous ambient congruence. -/
theorem cross_observation (b : Bool) (e : Fin 22) (i j : I4) :
    pairing (site b (reads b e).src i) ((motion b e).toEquiv (site b (reads b e).dst j)) =
      ∑ k,coeff b e k j * pairing (site b (reads b e).src i) (site b (reads b e).src k) := by
  rw [←lift_pair,motion_columns]
  change lor (frame b (reads b e).src i) (moved b e j)=_
  rw [moved,lor_right]
  apply Finset.sum_congr rfl
  intro k _
  rw [←lift_pair]; rfl

private theorem inverse_coeff (b : Bool) (e : Fin 22) (i j : I4) :
    (∑ k,coeff b e i k*coeff b (reverseMove e) k j)=if i=j then 1 else 0 := by
  have h := congrArg (zval b) (tables_inverse b e i j)
  rw [zval_dot] at h
  have a : ((reads b e).den:ℝ)≠0 := by exact_mod_cast (tables_den.1 b e).ne'
  have z : ((reads b (reverseMove e)).den:ℝ)≠0 := by exact_mod_cast (tables_den.1 b _).ne'
  simp only [Fin.sum_univ_four,coeff] at h ⊢
  by_cases eq : i=j <;> simp [eq,zval] at h ⊢ <;> field_simp [a,z] <;> linear_combination h

/-- Reversing a registered side cancels as an actual ambient isometry on
every point of hyperbolic space. Agreement on the four independent material
sites and the certified inverse coefficients suffice. -/
theorem physical_cancel (b : Bool) (e : Fin 22) (p : Point) :
    (motion b e).toEquiv ((motion b (reverseMove e)).toEquiv p)=p := by
  let m := reads b e
  let r := reverseMove e
  let n := reads b r
  have src : n.src=m.dst := (reverse_tags b e).1
  have dst : n.dst=m.src := (reverse_tags b e).2
  let composite := (motion b r).then (motion b e)
  have same : composite.toEquiv=Motion.id.toEquiv := by
    apply motion_ext b m.src
    intro j
    change unitLift ((motion b e).toEquiv ((motion b r).toEquiv (site b m.src j)))=frame b m.src j
    conv_lhs => rw [←dst,←motion_lift,motion_columns]
    change motionLift (motion b e) (combine (fun i=>coeff b r i j) (frame b n.src))=frame b m.src j
    rw [src]
    have step (i) : motionLift (motion b e) (frame b m.dst i)=moved b e i := by
      rw [frame,motion_lift]; exact motion_columns b e i
    simp only [combine,map_sum,map_smul,step,moved,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    calc _ = ∑ i,(∑ k,coeff b e i k*coeff b r k j) • frame b m.src i := by
             apply Finset.sum_congr rfl
             intro i _
             rw [Finset.sum_smul]
             apply Finset.sum_congr rfl; intro k _; rw [mul_comm]
         _ = _ := by simp [r,inverse_coeff,ite_smul]
  exact DFunLike.congr_fun same p

end
end SquareHex.MixedMoves
#print axioms SquareHex.MixedMoves.measured_gram
#print axioms SquareHex.MixedMoves.transition_exists
#print axioms SquareHex.MixedMoves.frame_spans
#print axioms SquareHex.MixedMoves.cross_observation
#print axioms SquareHex.MixedMoves.physical_cancel
