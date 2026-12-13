import MarkedMaterialPhysicalTiling

namespace SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Variable.Polygon KleinFans Template Internal Canonical Canonical.ConvexRegions.ReturnCodes
noncomputable section
def excess (v : Vec) : Z := ((∑ i,(v.num i).1)-(v.d:ℤ),∑ i,(v.num i).2)
def SphereCheck {S : Type*} {k : Nat} (P : Points S k) (D : Book k) (b : Bool) (T : Table S) :=
  ∀ a (j : Fin (P.size a)),let v:=D.vec (P.read a j)
    (0<v.d ∧ positive b (excess v)) ∨ ∃ p,Matches (T.tag a) v p

private theorem big {v : Vec} {b : Bool} (pos : 0<v.d) (h : positive b (excess v)) : 1<∑ i,value b v i := by
  have z:=pos_sound h
  have den : (0:ℝ)<v.d := by exact_mod_cast pos
  simp only [value,div_eq_mul_inv]
  rw [←Finset.sum_mul,←div_eq_mul_inv]
  apply (lt_div_iff₀ den).mpr
  simp [excess,zval,Fin.sum_univ_four] at z ⊢
  linarith

private theorem proto_time (k : SquareHex.RootCodes.Shape) (q : ℝ) (v : ModelIndex k) :
    unitLift (prototypePoint k q v) 3=commonTime k q := by rw [prototype_lift];rfl

private theorem obs (v : Point) : pairing Census.Geometry.origin v=unitLift v 3 := by
  simp [pairing,Census.Geometry.origin,Census.Geometry.V.dot,radius,unitLift,hom,four]

private theorem read_time (b : Bool) (t : I4) (v : Vec) :
    lift b t v 3=(∑ i,value b v i)*commonTime (shape t) (length b) := by
  have atj (i : I4) : frame b t i 3=commonTime (shape t) (length b) := proto_time _ _ _
  simp [lift,combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,atj,Finset.sum_mul]

variable {S : Type*} {b : Bool} {T : Table S} {s : S} {ok : Valid b T}
def observer (x : FlagLabel T s ok) := (representation.motion x.val.2).toEquiv Census.Geometry.origin
def level (x : FlagLabel T s ok) := commonTime (shape (T.tag x.val.1)) (length b)

theorem own_level (x : FlagLabel T s ok) {z : Point} (mem : z∈modeledSites x) :
    pairing (observer x) z=level x := by
  obtain ⟨_,⟨p,rfl⟩,rfl⟩:=mem
  exact (pairing_motion _ _ _).trans ((obs _).trans (proto_time _ _ p))

theorem outside_level (x : FlagLabel T s ok) {z : Point} {v : Vec}
    (h : material x v=unitLift z) (den : 0<v.d) (pos : positive b (excess v)) :
    level x<pairing (observer x) z := by
  let g:=representation.motion x.val.2
  let w:=g.toEquiv.symm z
  have e : g.toEquiv w=z := g.toEquiv.apply_symm_apply z
  have coords : lift b (T.tag x.val.1) v=unitLift w := by
    apply (linearPlacement x.val.2).injective
    rw [show linearPlacement x.val.2 (unitLift w)=unitLift z from (motion_lift g w).trans (congrArg unitLift e)]
    exact h
  rw [←e,observer,pairing_motion,obs,←coords,read_time]
  have ht : 0<level x := by
    have id : unitLift (site b (T.tag x.val.1) 0) 3=level x := proto_time _ _ _
    rw [←id]
    exact div_pos (show (0:ℝ)<1 by norm_num) (radius_pos _)
  exact lt_mul_of_one_lt_left ht (big den pos)

end
end SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud.own_level
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud.outside_level
