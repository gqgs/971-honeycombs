import E01ArchiveChartMatch
import E01OriginalSeamData
import E01ConnectedRecovery
namespace SquareHex.E01Mass.Centered.Seams
open Set Census.Geometry Census.Geometry.Orientation SquareHex.MaterialMass SquareHex.KleinNearest
open FreeInventory.Variable.Polygon
noncomputable section

def calibration (k : Key) : Motion := (archive_chart k).choose
def archivePoint (k : Key) (i : Id) := (calibration k).toEquiv (placement k i)
theorem archive_lift {k : Key} {i : Id} (hi : i∈material k) :
    unitLift (archivePoint k i)=MixedMoves.combine (coefficient (code i)) (MixedMoves.frame true (tag k)) :=
  (archive_chart k).choose_spec.2.2.2 i hi

private theorem sameValue (z : Q33) : value z=MixedMoves.zval true z := by
  norm_num [value,MixedMoves.zval,MixedMoves.rad]

private theorem coeff_exact {i v : Id} {e : Fin 22} (h : Exact (code i) (code v) e) (l : Fin 4) :
    (∑ j : Fin 4,coefficient (code i) j*MixedMoves.coeff true e l j)=coefficient (code v) l := by
  let m:=MixedMoves.longMove e
  have dn : (m.den:ℝ)≠0 := by exact_mod_cast (MixedMoves.tables_den.1 true e).ne'
  have di : ((code i).den:ℝ)≠0 := by exact_mod_cast h.1.ne'
  have dv : ((code v).den:ℝ)≠0 := by exact_mod_cast h.2.1.ne'
  have eq:=congrArg value (h.2.2 l)
  have pr : value (productEntry (code i) e l) =
    ∑ j : Fin 4,value (entry (code i) j.val)*MixedMoves.zval true (m.cols j l) := by
    simp only [productEntry,value_add,value_mul,Fin.sum_univ_four]
    simp [sameValue,m,add_assoc]
  simp only [value_scale,pr,Int.cast_mul,Int.cast_natCast] at eq
  have cf (u : Code) (j : Fin 4) : coefficient u j=value (entry u j.val)/u.den := rfl
  have matrix (j : Fin 4) : MixedMoves.coeff true e l j=MixedMoves.zval true (m.cols j l)/m.den := rfl
  have frac (f : Fin 4→ℝ) (z : ℝ) : (∑ j,f j/z)=(∑ j,f j)/z := by simp only [div_eq_mul_inv,Finset.sum_mul]
  simp only [cf,matrix,div_mul_div_comm,frac]
  apply (div_eq_div_iff (mul_ne_zero di dn) dv).mpr
  change ((code v).den:ℝ)*_ = (m.den*(code i).den:ℝ)*_ at eq
  linear_combination eq

/-- Every retained typed E01 step is the actual archived Klein motion on
every material site. Both endpoints are placed in the original physical frames. -/
theorem archive_step (s : Seam) {i : Id} (hi : i∈material (dst s)) :
    (MixedMoves.motion true (letter s)).toEquiv (archivePoint (dst s) i)=archivePoint (src s) (back s i) := by
  let e:=letter s
  let m:=MixedMoves.longMove e
  obtain ⟨source,target,read⟩:=retained s
  obtain ⟨limit,hback⟩:=read i hi
  have ar : Exact (code i) (code (back s i)) e := matrix_reads i e limit
  have image (j) : NativeSites.motionLift (MixedMoves.motion true e) (MixedMoves.frame true m.dst j)=MixedMoves.moved true e j :=
    (NativeSites.motion_lift _ _).trans (MixedMoves.motion_columns true e j)
  apply inject_lift
  rw [←NativeSites.motion_lift,archive_lift hi,archive_lift hback,source,target]
  change NativeSites.motionLift (MixedMoves.motion true e) (MixedMoves.combine _ (MixedMoves.frame true m.dst))=MixedMoves.combine _ (MixedMoves.frame true m.src)
  simp only [MixedMoves.combine,map_sum,map_smul,image,MixedMoves.moved,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  rw [←Finset.sum_smul,coeff_exact ar]
  rfl

theorem original_back {row : Fin 14} {a : Fin 44} {r : Fin 4} (allowed : permits row a r)
    {i : Id} (hi : i∈originalList row (next row a r)) :
    ∃ j∈originalList row a,(MixedMoves.motion true (rowLetter row a r)).toEquiv
      (archivePoint (atState row (next row a r)) i)=archivePoint (atState row a) j := by
  let s:=rowSeam row a r
  obtain ⟨_,head_state,tail_state,edge,_⟩:=(bound_rows row a r).mp allowed
  have m : i∈material (dst s) := tail_state.symm ▸ (original_binding _ _).1 _ hi
  refine ⟨back s i,(original_binding _ _).2 _ ?_,?_⟩
  · rw [←head_state];exact ((retained s).2.2 i m).2
  · rw [←head_state,←tail_state,←edge];exact archive_step s m

def registeredChart (row : Fin 14) (a : Fin 44) (g : Motion) : MaterialChart :=
  ⟨atState row a,(calibration (atState row a)).then g⟩

/-- An original row's material seam compatibility follows from its quotient
rank and the usual developed flag update by the archived transition motion. -/
theorem registered_back (row : Fin 14) (a : Fin 44) (r : Fin 4) (ok : permits row a r)
    (g h : Motion) (motionUpdate : ∀ p,h.toEquiv p=g.toEquiv ((MixedMoves.motion true (rowLetter row a r)).toEquiv p)) :
    (registeredChart row a g).back (registeredChart row (next row a r) h) := by
  intro j hj
  obtain ⟨i,hi,move⟩:=original_back ok ((original_binding row _).2 _ hj)
  refine ⟨i,(original_binding row _).1 _ hi,?_⟩
  change g.toEquiv (archivePoint _ i)=h.toEquiv (archivePoint _ j)
  rw [motionUpdate,move]

/-- Realization criterion for each one of the original fourteen row/word settings.
A convex connected flag component needs only its actual quotient state and
standard frame update at each retained step. Its corners, constituent bodies,
and the complete intrinsic subdivision then follow. -/
theorem recovered_registered {F : Type*} (row : Fin 14) (state : F→Fin 44) (pose : F→Motion)
    (base : F) (edge : F→F→Prop) (connected : ∀ x y,Relation.ReflTransGen edge x y)
    (update : ∀ {x y},edge x y → ∃ r,permits row (state x) r ∧ state y=next row (state x) r ∧
      ∀ p,(pose y).toEquiv p=(pose x).toEquiv ((MixedMoves.motion true (rowLetter row (state x) r)).toEquiv p))
    (convex : Convex ℝ (flat '' (⋃ x,body (registeredChart row (state x) (pose x)).vertices))) :
    let C x:=registeredChart row (state x) (pose x)
    let N:=⋃ x,body (C x).vertices
    (corners N).Finite ∧ corners N=(⋃ x,(C x).vertices) ∧ recovered N=range (fun x=>body (C x).vertices) := by
  apply recovered_component _ base edge connected _ convex
  intro x y h
  obtain ⟨r,ok,eq,mv⟩:=update h
  simpa only [eq] using registered_back row (state x) r ok (pose x) (pose y) mv

end
end SquareHex.E01Mass.Centered.Seams
#print axioms SquareHex.E01Mass.Centered.Seams.archive_step
#print axioms SquareHex.E01Mass.Centered.Seams.original_back
#print axioms SquareHex.E01Mass.Centered.Seams.registered_back
#print axioms SquareHex.E01Mass.Centered.Seams.recovered_registered
