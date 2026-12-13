import NativeDevelopedConvexBody

namespace SquareHex.MixedMoves.Canonical.ConvexRegions.ReturnCodes
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Variable.Polygon KleinFans Template Internal Marked
set_option autoImplicit false
noncomputable section

structure V where
  d : ℕ
  num : Col

def value (b : Bool) (v : V) (j : I4) : ℝ := zval b (v.num j)/v.d
def lift (b : Bool) (t : I4) (v : V) := combine (value b v) (frame b t)

theorem coord_lift (b : Bool) (t : I4) (v : V) (j : I4) :
    (Panels.basis b t).coord j (lift b t v)=value b v j := by
  have eq : frame b t=(Panels.basis b t : I4→R4) := (coe_basisOfTopLeSpanOfCardEqFinrank ..).symm
  simp [lift,combine,eq,Module.Basis.coord_apply,Finsupp.single_apply]

def checked (b : Bool) (e : Fin 22) (u v : V) : Prop :=
  0<u.d ∧ 0<v.d ∧ ∀ i,zscale v.d (zdot b (fun j=>(reads b e).cols j i) u.num)=
    zscale ((reads b e).den*u.d) (v.num i)
instance (b : Bool) (e : Fin 22) (u v : V) : Decidable (checked b e u v) := by unfold checked;infer_instance

theorem apply_checked {b : Bool} {e : Fin 22} {u v : V} (ok : checked b e u v) :
    linearPlacement (element b e) (lift b (reads b e).dst u)=lift b (reads b e).src v := by
  have den : ((reads b e).den:ℝ)≠0 := by exact_mod_cast (tables_den.1 b e).ne'
  have ud : (u.d:ℝ)≠0 := by exact_mod_cast ok.1.ne'
  have vd : (v.d:ℝ)≠0 := by exact_mod_cast ok.2.1.ne'
  have coefficient (i : I4) : (∑ j,value b u j*coeff b e i j)=value b v i := by
    have eq := congrArg (zval b) (ok.2.2 i)
    rw [zval_scale,zval_scale,zval_dot,Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at eq
    unfold coeff value
    simp_rw [div_mul_div_comm,div_eq_mul_inv]
    rw [←Finset.sum_mul]
    field_simp
    rw [mul_comm (∑ _,_)]
    convert eq using 1 <;> simp [mul_comm,mul_assoc]
  have mv (j : I4) : linearPlacement (element b e) (frame b (reads b e).dst j)=moved b e j :=
    (motion_lift (motion b e) _).trans (motion_columns b e j)
  simp only [lift,combine,map_sum,map_smul,mv,moved,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_smul,coefficient]

def along (b : Bool) (es : List (Fin 22)) := (es.map (element b)).prod

/-- Auxiliary vectors are independent certificates for the column action of
a word. Its true Lorentz motion is evaluated in the ordered material basis. -/
inductive Run (b : Bool) : List (Fin 22) → I4 → I4 → V → V → Prop
 | done (t : I4) (u : V) : Run b [] t t u u
 | more {e es t u v z} : checked b e v z → Run b es (reads b e).dst t u v →
     Run b (e::es) (reads b e).src t u z

theorem Run.realizes {b : Bool} {es : List (Fin 22)} {s t : I4} {u v : V} (run : Run b es s t u v) :
    linearPlacement (along b es) (lift b t u)=lift b s v := by
  induction run with
  | done=>exact DFunLike.congr_fun one_lift _
  | more ok _ ih=>rw [show along _ (_::_)=_*along _ _ from rfl,compose_ray,ih,apply_checked ok]

/-- If M²u+u=a Mu and a≥2, any coordinate increasing from a nonnegative
initial value strictly increases along the entire forward orbit. -/
theorem drift_no_period (g : GroupOfMotions) (u : R4) (f : R4 →ₗ[ℝ] ℝ) (a : ℝ)
    (bnd : 2≤a) (recurrence : linearPlacement g (linearPlacement g u)+u=a • linearPlacement g u)
    (start : 0≤f u) (step : f u<f (linearPlacement g u)) : ∀ n, 0 < n → g^n ≠ 1 := by
  let z (n : Nat) := f (linearPlacement (g^n) u)
  have base : z 0=f u := by
    change f (linearPlacement (g^0) u)=_
    rw [pow_zero,show linearPlacement 1 u=u from DFunLike.congr_fun one_lift _]
  have one : z 1=f (linearPlacement g u) := by simp [z]
  have recur (n : Nat) : z (n+2)+z n=a*z (n+1) := by
    have h := congrArg (fun w : R4=>f (linearPlacement (g^n) w)) recurrence
    simpa only [map_add,map_smul,smul_eq_mul,z,pow_succ,compose_ray] using h
  have rises (n : Nat) : 0≤z n ∧ z n<z (n+1) := by
    induction n with
    | zero=>rw [base,one];exact ⟨start,step⟩
    | succ n ih=>
      have pos := lt_of_le_of_lt ih.1 ih.2
      exact ⟨pos.le,by nlinarith [recur n,mul_nonneg (sub_nonneg.mpr bnd) pos.le]⟩
  intro n hn period
  have strict := (strictMono_nat_of_lt_succ (fun j=>(rises j).2)) hn
  have eq : z n=z 0 := by
    change f (linearPlacement (g^n) u)=_
    rw [period,show linearPlacement 1 u=u from DFunLike.congr_fun one_lift _,base]
  exact strict.ne eq.symm

end
end SquareHex.MixedMoves.Canonical.ConvexRegions.ReturnCodes
#print axioms SquareHex.MixedMoves.Canonical.ConvexRegions.ReturnCodes.apply_checked
#print axioms SquareHex.MixedMoves.Canonical.ConvexRegions.ReturnCodes.Run.realizes
#print axioms SquareHex.MixedMoves.Canonical.ConvexRegions.ReturnCodes.drift_no_period
