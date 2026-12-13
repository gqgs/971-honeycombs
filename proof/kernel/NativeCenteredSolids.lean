import NativeBlockShapes
import NativeInteriorLifts

/-! Centered physical prototypes of every size, in the same Lorentz/Klein
chart as the measured native cells. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon SquareHex.NativeWall
open SquareHex.RootCodes
noncomputable section

/-- Euclidean simple-root coordinates with Gram matrix of the selected solid. -/
def spatial (k : Shape) (v : RootCodes.Z3) : V :=
  let x : ℝ := v.1
  let y : ℝ := v.2.1
  let z : ℝ := v.2.2
  match k with
  | .cube => ⟨Real.sqrt 2*x,Real.sqrt 2*y,Real.sqrt 2*z⟩
  | .prism => ⟨x-y+(Real.sqrt 6/3)*z,-x+(Real.sqrt 6/3)*z,y+(Real.sqrt 6/3)*z⟩
  | .trunc => ⟨x-y+z,x-z,y⟩

theorem spatial_dot (k : Shape) (i j : RootCodes.Z3) :
    (spatial k i).dot (spatial k j)=(RootCodes.ip (RootCodes.gram k) i j:ℝ) := by
  rcases i with ⟨a,b,c⟩; rcases j with ⟨d,e,f⟩
  have s := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have t := Real.sq_sqrt (by norm_num : (0:ℝ)≤6)
  cases k <;> simp [spatial,V.dot,RootCodes.ip,RootCodes.dot,mat,RootCodes.gram] <;> ring_nf <;>
    first | (rw [s]; ring) | (rw [t]; ring)

def normCode : Shape → ℤ | .cube => 6 | .prism => 10 | .trunc => 20

theorem shell_norm (k : Shape) (i : ModelIndex k) : RootCodes.ip (RootCodes.gram k) i.val i.val=normCode k := by
  have test (j : Shape) : ∀ z∈modelVertices j, RootCodes.ip (RootCodes.gram j) z z=normCode j := by
    cases j <;> decide
  exact test k i.val i.property

def spatialScale (q : ℝ) := Real.sqrt ((q-1)/28)
def commonTime (k : Shape) (q : ℝ) := Real.sqrt (1+7*(spatialScale q)^2*(normCode k:ℝ))
def prototypeLift (k : Shape) (q : ℝ) (i : ModelIndex k) : R4 :=
  let v := spatial k i.val
  let s := spatialScale q
  four (s*v.x) (s*v.y) (s*v.z) (commonTime k q)

private theorem time_arg (k : Shape) (q : ℝ) : 0<1+7*(spatialScale q)^2*(normCode k:ℝ) := by
  have pos : (0:ℝ)≤(normCode k:ℝ) := by cases k <;> norm_num [normCode]
  positivity

private theorem proto_pair (k : Shape) (q : ℝ) (i j : ModelIndex k) :
    lor (prototypeLift k q i) (prototypeLift k q j)=
      1+7*(spatialScale q)^2*((normCode k:ℝ)-(RootCodes.ip (RootCodes.gram k) i.val j.val:ℝ)) := by
  have h := spatial_dot k i.val j.val
  have t := Real.sq_sqrt (time_arg k q).le
  change (commonTime k q)^2=_ at t
  simp only [V.dot] at h
  simp [prototypeLift,lor,evalRow,linear,Fin.sum_univ_four,weight,four]
  rw [←h]
  linear_combination t

theorem prototype_future (k : Shape) (q : ℝ) (i : ModelIndex k) : physicalLift (prototypeLift k q i) := by
  apply of_time
  · rw [proto_pair,shell_norm]; ring
  · change 0<commonTime k q
    exact Real.sqrt_pos.mpr (time_arg k q)

def prototypePoint (k : Shape) (q : ℝ) (i : ModelIndex k) : Point := (prototype_future k q i).choose
theorem prototype_lift (k : Shape) (q : ℝ) (i : ModelIndex k) :
    unitLift (prototypePoint k q i)=prototypeLift k q i := (prototype_future k q i).choose_spec.symm

private theorem polar (k : Shape) (i j : ModelIndex k) :
    RootCodes.ip (RootCodes.gram k) (i.val-j.val) (i.val-j.val) =
      2*(normCode k-RootCodes.ip (RootCodes.gram k) i.val j.val) := by
  have a := shell_norm k i; have b := shell_norm k j
  simp only [RootCodes.ip,RootCodes.dot,mat,Prod.fst_sub,Prod.snd_sub] at *
  linear_combination a+b

theorem prototype_metric {q : ℝ} (hq : 1<q) (k : Shape) (i j : ModelIndex k) :
    pairing (prototypePoint k q i) (prototypePoint k q j)=
       1+(q-1)/8*(RootCodes.ip (RootCodes.gram k) (i.val-j.val) (i.val-j.val):ℝ) := by
  rw [←lift_pair,←show ∀ x y,lor x y=Projective.form x y from fun _ _=>rfl,prototype_lift,prototype_lift,proto_pair,polar]
  have s : (spatialScale q)^2=(q-1)/28 := Real.sq_sqrt (by linarith)
  rw [s]; push_cast; ring

def prototypeBody (k : Shape) (q : ℝ) := convexHull ℝ (flat '' range (prototypePoint k q))

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.prototype_metric
