import E01CenteredFrameBinding
import NativeOrbitCodes
namespace SquareHex.E01Mass.Centered
open Set Census.Geometry Census.Geometry.Orientation SquareHex.MaterialMass
open private scaled_read vals axes fields from E01CenteredFrameBinding
noncomputable section
def solid (k : Key) : RootCodes.Shape := if tag k=0 then .cube else .prism
def root (k : Key) (i : Id) : RootCodes.Z3 :=
  ((x (tag k) (code i)).1,(y (tag k) (code i)).1,(z (tag k) (code i)).1)
def archiveTag (a : Fin 44) : Fin 4 :=
  (#[0,0,0,3,3,0,2,1,1,2,0,2,1,1,2,0,0,3,0,3,0,0,0,0,3,0,3,0,0,2,1,1,2,0,2,1,1,2,0,3,3,0,0,0] : Array (Fin 4))[a.val]!

set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem source_tags : ∀ row a,tag (atState row a)=archiveTag a := by decide +kernel
/-- Coverage and nonduplication for the actual earlier RootCodes.modelVertices. -/
theorem source_shell : ∀ k : Key,
    (model k).toFinset.image (root k)=RootCodes.modelVertices (solid k) ∧
    ∀ i∈model k,∀ j∈model k, root k i=root k j → i=j := by decide +kernel
private theorem shell_read : ∀ k : Key,∀ i∈model k,
    let v:=code i;let t:=tag k;let a:=root k i
    v.den=1 ∧ total v=ofInt 1 ∧ x t v=ofInt a.1 ∧ y t v=ofInt a.2.1 ∧ z t v=ofInt a.2.2 := by decide +kernel
private theorem polar : ∀ k : Key,∀ i∈model k,∀ j∈model k,
    let ip:=RootCodes.ip (RootCodes.gram (solid k));let a:=root k i;let b:=root k j
    ip (a-b) (a-b)=2*(baseNorm (tag k)-ip a b) := by decide +kernel

private def euclid (t : Fin 4) (v : RootCodes.Z3) : V :=
  if t=0 then ⟨v.1,v.2.1,v.2.2⟩ else ⟨(v.1:ℝ)-v.2.1/2,Real.sqrt 3*v.2.1/2,v.2.2⟩
private theorem euclid_dot (k : Key) (a b : RootCodes.Z3) :
    2*(euclid (tag k) a).dot (euclid (tag k) b)=(RootCodes.ip (RootCodes.gram (solid k)) a b : ℝ) := by
  by_cases h : tag k=0
  · simp [euclid,solid,h,V.dot,RootCodes.ip,RootCodes.gram,RootCodes.mat,RootCodes.dot];ring
  · simp [euclid,solid,h,V.dot,RootCodes.ip,RootCodes.gram,RootCodes.mat,RootCodes.dot]
    linear_combination ((a.2.1:ℝ)*b.2.1/2)*Real.sq_sqrt (by norm_num : (0:ℝ)≤3)

private def liftSolid (k : Key) (v : RootCodes.Z3) : Lift :=
  let u:=euclid (tag k) v
  ![spatialScale*u.x,spatialScale*u.y,spatialScale*u.z,centerTime (tag k)]
private theorem model_lift {k : Key} {i : Id} (hi : i∈model k) :
    normalized (placement k i)=liftSolid k (root k i) := by
  obtain ⟨d,m,X,Y,Z⟩:=shell_read k i hi
  rw [scaled_read ((certified k).1 _ hi),d]
  simp only [Nat.cast_one,inv_one,one_smul]
  funext l;fin_cases l <;> by_cases h : tag k=0 <;>
    simp only [axes,LinearMap.coe_mk,AddHom.coe_mk,vals,fields,liftSolid,euclid,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,
      X,Y,Z,m,value_ofInt] <;> simp [h]

private def formL (a b : Lift) : ℝ := a 3*b 3-7*(a 0*b 0+a 1*b 1+a 2*b 2)
private theorem pair_read (p q : Point) : formL (normalized p) (normalized q)=pairing p q := by
  simp [formL,normalized,Orientation.coord,pairing,V.dot,div_eq_mul_inv];ring

def edgeCosh : ℝ := (7+Real.sqrt 33)/2
/-- The full physical pair-distance formula is the one in
NativeSites.prototype_metric, with the original archive gram and vertices. -/
theorem prototype_metric {k : Key} {i j : Id} (hi : i∈model k) (hj : j∈model k) :
    pairing (placement k i) (placement k j) =
    1+(edgeCosh-1)/8*(RootCodes.ip (RootCodes.gram (solid k)) (root k i-root k j) (root k i-root k j):ℝ) := by
  rw [←pair_read,model_lift hi,model_lift hj]
  let a:=euclid (tag k) (root k i);let b:=euclid (tag k) (root k j)
  have step : formL (liftSolid k (root k i)) (liftSolid k (root k j)) =
      centerTime (tag k)^2-7*spatialScale^2*a.dot b := by
    simp [formL,liftSolid,a,b,V.dot];ring
  rw [step,centerTime_sq]
  have sc : spatialScale^2=2*delta/7 := Real.sq_sqrt (by unfold delta;positivity)
  have dot := euclid_dot k (root k i) (root k j)
  change 2*a.dot b = _ at dot
  rw [polar k i hi j hj,sc]
  push_cast
  have f : (edgeCosh-1)/8=delta/2 := by unfold edgeCosh delta;ring
  rw [f]
  linear_combination -delta*dot

end
end SquareHex.E01Mass.Centered
#print axioms SquareHex.E01Mass.Centered.source_tags
#print axioms SquareHex.E01Mass.Centered.source_shell
#print axioms SquareHex.E01Mass.Centered.prototype_metric
