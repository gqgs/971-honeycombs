import KleinPhysicalFan
import GeometricMotionOrientation

/-! Intrinsic corner Gram data, recovered directly from the fixed model sites.
The bilinear Klein tangent formula is from v1.0.1 GeometricSiteTangent. -/
namespace FreeInventory.Klein.Metric
open Census Census.Geometry Census.Geometry.Orientation Variable Real Set
noncomputable section
def dot (d e : Triple) : ℝ := d.1*e.1+d.2.1*e.2.1+d.2.2*e.2.2

noncomputable def form (o : Point) (d e : Triple) : ℝ :=
  7*dot d e + (49/(1-7*o.val.dot o.val))*dot (flat o) d*dot (flat o) e


theorem scale (o : Point) (s t : ℝ) (d e : Triple) :
    form o (s • d) (t • e) = s*t*form o d e := by simp [form,dot]; ring

theorem positive (o : Point) {d : Triple} (nd : d≠0) : 0<form o d d := by
  have non : 0<dot d d := by
    contrapose! nd
    simp [dot] at nd
    have a : d.1=0 := by nlinarith only [nd,sq_nonneg d.1,sq_nonneg d.2.1,sq_nonneg d.2.2]
    have b : d.2.1=0 := by nlinarith only [nd,sq_nonneg d.1,sq_nonneg d.2.1,sq_nonneg d.2.2]
    have c : d.2.2=0 := by nlinarith only [nd,sq_nonneg d.1,sq_nonneg d.2.1,sq_nonneg d.2.2]
    exact Prod.ext a (Prod.ext b c)
  have k : 0<49/(1-7*o.val.dot o.val) := div_pos (by norm_num) (sub_pos.mpr o.property)
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) non)
    (by rw [mul_assoc]; exact mul_nonneg k.le (mul_self_nonneg _))

theorem normalized (o : Point) {v : Triple} (h : v≠0) :
    form o ((Real.sqrt (form o v v))⁻¹ • v) ((Real.sqrt (form o v v))⁻¹ • v)=1 := by
  rw [scale,←mul_inv,←sq,Real.sq_sqrt (positive o h).le,inv_mul_cancel₀ (positive o h).ne']

private theorem polar (o y z : Point) :
    form o (flat y-flat o) (flat z-flat o) =
      (pairing o y*pairing o z-pairing y z)*(radius y*radius z) := by
  have frac (a b c r s t : ℝ) (hr : r≠0) (hs : s≠0) (ht : t≠0) :
      (a/(r*s)*(b/(r*t))-c/(s*t))*(s*t)=(a*b-r^2*c)/r^2 := by
    field_simp
  have den := (sub_pos.mpr o.property).ne'
  unfold pairing
  rw [frac _ _ _ _ _ _ (radius_pos _).ne' (radius_pos _).ne' (radius_pos _).ne',radius_sq]
  let d := 1-7*o.val.dot o.val
  have mul (a b c : ℝ) : (7*a+49/d*b*c)*d=7*a*d+49*b*c := by
    field_simp [show d≠0 from den]
  apply (eq_div_iff den).mpr
  change (7*_+49/d*_*_)*d=_
  rw [mul]
  simp only [dot,flat,xyz,d,V.dot,Prod.fst_sub,Prod.snd_sub]
  ring

noncomputable def edgeDir (o y : Point) : Triple :=
  (radius y*Real.sqrt 63)⁻¹ • (flat y-flat o)

theorem edge_pair (o y z : Point) : form o (edgeDir o y) (edgeDir o z) =
    (pairing o y*pairing o z-pairing y z)/63 := by
  rw [edgeDir,edgeDir,scale,polar]
  have s : (Real.sqrt 63)^2=63 := Real.sq_sqrt (by norm_num)
  field_simp [(radius_pos y).ne',(radius_pos z).ne',show Real.sqrt 63≠0 by positivity]
  ring_nf; rw [s]

private theorem positivePair (y z : Point) : 0<pairing y z :=
  div_pos (ChamberNearest.Klein.mixedPositive y z) (mul_pos (radius_pos y) (radius_pos z))


def gram (k : Kind) (b c : Z3) : Int :=
  let n := numerator k b c
  let d := gap k b * gap k c
  if b=c then 9 else if n=64*d then 8 else if n=225*d then 7 else 6

def gramAt (k : Kind) (a : Z3) (i j : Fin 3) := gram k (nextSite k a i) (nextSite k a j)

def wedgeAt (k : Kind) (a : Z3) (i : Fin 3) : Wedge := match k with
  | .tetra => .t33
  | .truncatedTetra => if gramAt k a (i+1) (i+2)=8 then .u66 else .u36
  | .truncatedOcta => if gramAt k a (i+1) (i+2)=7 then .v66 else .v46

def zlabels : Wedge → Int × Int × Int
  | .t33 => (1,1,1) | .u36 => (1,3,3) | .u66 => (3,3,1)
  | .v46 => (2,3,3) | .v66 => (3,3,2)

private def gramCheck (k : Kind) (a : Z3) : Bool := (List.finRange 3).all fun i =>
  (List.finRange 3).all (fun j =>
    let x := nextSite k a i
    let y := nextSite k a j
    let h := 64-7*gramAt k a i j
    decide (0<h ∧ numerator k x y=h^2*(gap k x*gap k y))) &&
  (let j := i+1
   let l := i+2
   let u := 9-gramAt k a i j
   let v := 9-gramAt k a i l
   let w := 9-gramAt k a j l
   decide ((u,v,w)=zlabels (wedgeAt k a i) ∨ (v,u,w)=zlabels (wedgeAt k a i)))

private def tagsCheck (k : Kind) (a : Z3) := [Wedge.t33,.u36,.u66,.v46,.v66].all fun w =>
  decide ((∑ i, if wedgeAt k a i=w then 1 else 0 : Nat) = (tileRow k).entry w)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem archive (k : Kind) : (sites k).all (fun a => gramCheck k a && tagsCheck k a)=true := by
  cases k <;> decide +kernel

private theorem data {k : Kind} {a : Z3} (ha : a∈sites k) :
    gramCheck k a=true ∧ tagsCheck k a=true :=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp (archive k) a ha)

theorem tag_count {k : Kind} {a : Z3} (ha : a∈sites k) (w : Wedge) :
    (∑ i, if wedgeAt k a i=w then 1 else 0 : Nat)=(tileRow k).entry w :=
  of_decide_eq_true (List.all_eq_true.mp (data ha).2 w (by cases w <;> decide))

theorem gram_placed (g : Motion) {k : Kind} {a : Z3} (ha : a∈sites k) (i j : Fin 3) :
    let o := g.toEquiv (placedSite k a ha)
    form o (edgeDir o (endpoint g ha i)) (edgeDir o (endpoint g ha j))=(gramAt k a i j:ℝ)/9 := by
  dsimp only
  let o := g.toEquiv (placedSite k a ha)
  have d := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (data ha).1 i (by simp))
  have p := of_decide_eq_true (List.all_eq_true.mp d.1 j (by simp))
  let xi := nextSite k a i
  let xj := nextSite k a j
  let G := gramAt k a i j
  have exactP : (0:ℝ)<64-7*(G:ℝ) := by exact_mod_cast p.1
  have eq : (numerator k xi xj:ℝ)=(64-7*(G:ℝ))^2*((gap k xi:ℝ)*(gap k xj:ℝ)) := by exact_mod_cast p.2
  have den : (gap k xi:ℝ)*(gap k xj:ℝ) ≠ 0 := (mul_pos
    (by exact_mod_cast positiveGap k (next_mem ha i).1)
    (by exact_mod_cast positiveGap k (next_mem ha j).1)).ne'
  have scalar : pairing (endpoint g ha i) (endpoint g ha j)=64-7*(G:ℝ) := by
    apply (sq_eq_sq₀ (positivePair _ _).le exactP.le).mp
    rw [pairing_sq]
    simp only [endpoint,g.metric,siteDistance]
    exact (div_eq_iff den).mpr eq
  have eight (r : Fin 3) : pairing o (endpoint g ha r)=8 := by
    have z := (pairing_sq o (endpoint g ha r)).trans ((g.metric _ _).trans
      ((edge_iff_distance _ ha (next_mem ha r).1).mp (next_mem ha r).2))
    nlinarith [positivePair o (endpoint g ha r)]
  change form o (edgeDir o _) (edgeDir o _) = (G:ℝ)/9
  rw [edge_pair,eight,eight,scalar]
  ring

/-- Cosine of the angle between the two transverse projections of three unit
edge directions in the tangent inner product, with pairwise cosines u,v,w. -/
def projectedCosine (u v w : ℝ) := (w-u*v)/√((1-u^2)*(1-v^2))

theorem projected_side_formula (a b c : ℝ) {t : ℝ} (tp : 0<t) :
    projectedCosine (1-a*t) (1-b*t) (1-c*t) = P a b c t/√(D a b t) := by
  have eq : (1-(1-a*t)^2)*(1-(1-b*t)^2)=t^2*D a b t := by dsimp [D]; ring
  have num : 1-c*t-(1-a*t)*(1-b*t)=t*P a b c t := by dsimp [P]; ring
  rw [projectedCosine,eq,num,sqrt_mul (sq_nonneg t),sqrt_sq tp.le,mul_div_mul_left _ _ tp.ne']

private theorem swap_sides (a b c : ℝ) : projectedCosine a b c=projectedCosine b a c := by
  simp [projectedCosine,mul_comm]

theorem projected_wedge {k : Kind} {a : Z3} (ha : a∈sites k) (i : Fin 3) :
    projectedCosine ((gramAt k a i (i+1):ℝ)/9) ((gramAt k a i (i+2):ℝ)/9)
      ((gramAt k a (i+1) (i+2):ℝ)/9) = cosine (wedgeAt k a i) (1/9) := by
  let u := gramAt k a i (i+1)
  let v := gramAt k a i (i+2)
  let z := gramAt k a (i+1) (i+2)
  let w := wedgeAt k a i
  have d := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (data ha).1 i (by simp))
  have cond : (9-u,9-v,9-z)=zlabels w ∨ (9-v,9-u,9-z)=zlabels w := of_decide_eq_true d.2
  change projectedCosine ((u:ℝ)/9) ((v:ℝ)/9) ((z:ℝ)/9)=cosine w (1/9)
  have one (w : Wedge) (u v z : Int) (hit : (9-u,9-v,9-z)=zlabels w) :
      projectedCosine ((u:ℝ)/9) ((v:ℝ)/9) ((z:ℝ)/9)=cosine w (1/9) := by
    have casts (k : Wedge) : (((zlabels k).1:ℝ),((zlabels k).2.1:ℝ),((zlabels k).2.2:ℝ))=labels k := by
      cases k <;> norm_num [zlabels,labels]
    have hx : ((9-u:ℤ):ℝ)=(labels w).1 := by rw [←casts w,←hit]
    have hy : ((9-v:ℤ):ℝ)=(labels w).2.1 := by rw [←casts w,←hit]
    have hz : ((9-z:ℤ):ℝ)=(labels w).2.2 := by rw [←casts w,←hit]
    push_cast at hx hy hz
    rw [show (u:ℝ)/9=1-(labels w).1*(1/9) by linarith,
        show (v:ℝ)/9=1-(labels w).2.1*(1/9) by linarith,
        show (z:ℝ)/9=1-(labels w).2.2*(1/9) by linarith,projected_side_formula _ _ _ (by norm_num)]
    cases w <;> rfl
  rcases cond with h|h
  · exact one _ _ _ _ h
  · rw [swap_sides]; exact one _ _ _ _ h

#print axioms gram_placed
#print axioms tag_count
#print axioms projected_wedge
end
end FreeInventory.Klein.Metric
