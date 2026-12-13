import RegularPolygonFlags

namespace FreeInventory.Variable.Polygon
open Census Census.Geometry Census.Geometry.Orientation Klein.Metric Real
noncomputable section

def faceTypes : Wedge→FaceLabel×FaceLabel×FaceLabel
  | .t33 => (.tri,.tri,.tri)
  | .u36 => (.tri,.hex,.hex)
  | .u66 => (.hex,.hex,.tri)
  | .v46 => (.quad,.hex,.hex)
  | .v66 => (.hex,.hex,.quad)

/-- Two actual rays at a physical corner lie on this polygon and have
the full angle of its center–midpoint–tip flag. -/
structure FaceAt (l : ℝ) (f : FaceLabel) (o p q : Point) where
  flag : Flag l f
  common : flag.tip=o
  bisected : tangentCos o p q=faceCos flag

structure Corner (l : ℝ) (o x : Point) where
  w : Wedge
  y : Point
  z : Point
  first : FaceAt l (faceTypes w).1 o x y
  second : FaceAt l (faceTypes w).2.1 o x z
  opposite : FaceAt l (faceTypes w).2.2 o y z

def measured {l : ℝ} {o x : Point} (c : Corner l o x) : ℝ :=
  arccos (projectedCosine (tangentCos o x c.y) (tangentCos o x c.z) (tangentCos o c.y c.z))

theorem measured_is_wedge {l : ℝ} (lp : 0<l) {o x : Point} (c : Corner l o x) :
    measured c=angle c.w (1/(1+cosh l)) := by
  have param (w : Wedge) :
      (parameter (faceTypes w).1,parameter (faceTypes w).2.1,parameter (faceTypes w).2.2)=labels w := by
    cases w <;> rfl
  have u := congrArg Prod.fst (param c.w)
  have v := congrArg (fun p : ℝ×ℝ×ℝ => p.2.1) (param c.w)
  have z := congrArg (fun p : ℝ×ℝ×ℝ => p.2.2) (param c.w)
  change parameter (faceTypes c.w).1=(labels c.w).1 at u
  change parameter (faceTypes c.w).2.1=(labels c.w).2.1 at v
  change parameter (faceTypes c.w).2.2=(labels c.w).2.2 at z
  have pos : 0<1/(1+cosh l) := by positivity
  rw [measured,c.first.bisected,c.second.bisected,c.opposite.bisected,
      face_formula lp,face_formula lp,face_formula lp,u,v,z,projected_side_formula _ _ _ pos]
  cases h : c.w <;> rfl

/-- Each wedge has a material edge with an ordered cycle of matching face
types. The sum is taken on the physical Klein corner data. Different wedge
types may have different witness edges. -/
def MeasuredFans (l : ℝ) : Prop := ∀ w : Wedge, ∃ (o x : Point) (f : FaceLabel)
    (cs : List (Corner l o x)), pairing o x=cosh l ∧ Walk f (cs.map Corner.w) f ∧
    w∈cs.map Corner.w ∧ (cs.map measured).sum=2*π

theorem measured_fans_force_length {l : ℝ} (lp : 0<l) (fans : MeasuredFans l) : cosh l=8 := by
  apply (cyclic_edge_cosine_iff (Real.one_lt_cosh.mpr lp.ne')).mp
  intro w
  obtain ⟨o,x,f,cs,_,walk,mem,total⟩ := fans w
  refine ⟨f,cs.map Corner.w,walk,mem,?_⟩
  unfold fanAngle
  rw [List.map_map]
  convert total using 2
  exact List.map_congr_left fun c _ => (measured_is_wedge lp c).symm

#print axioms measured_is_wedge
#print axioms measured_fans_force_length
end
end FreeInventory.Variable.Polygon
