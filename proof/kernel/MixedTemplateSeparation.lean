import MixedTemplateTransport

/-! Read separating rows in the physical root basis. A bit is permission to
use a halfspace only after testing its four corner evaluations. -/
namespace SquareHex.MixedMoves.Template
open Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Variable.Polygon Set
noncomputable section
variable {I : Type*} {b : Bool} {T : Atlas I}

def developedRay (H : Checked b T) (t : I) (j : I4) :=
  motionLift (representation.motion (placement H t)) (Panels.ray b (T.tag t) j)

def cornerNum (T : Atlas I) (t : I) (j i : I4) : Z :=
  zsum (fun k=>zscale (Panels.weights (T.tag t) j k) (T.entry t k i))

private theorem dot_corner (H : Checked b T) (t : I) (j : I4) :
    developedRay H t j=combine (fun i=>zval b (cornerNum T t j i)/T.denominator)
      (frame b (T.tag T.root)) := by
  have h (k) := placement_fits H t k
  simp only [developedRay,Panels.ray,combine,map_sum,map_smul,h,vector,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have eval (v : I4→Z) : zval b (zsum v)=∑ k,zval b (v k) := by
    simp [zsum,zval,Fin.sum_univ_four]; ring
  rw [cornerNum,eval,div_eq_mul_inv,Finset.sum_mul,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [zval_scale,div_eq_mul_inv,mul_assoc]

def linearRow (b : Bool) (t : I4) (w : Col) : R4 →ₗ[ℝ] ℝ :=
  ∑ i,zval b (w i) • (Panels.basis b t).coord i

theorem row_apply (b : Bool) (t : I4) (w : Col) (c : I4→ℝ) :
    linearRow b t w (combine c (frame b t))=∑ i,zval b (w i)*c i := by
  have eq : frame b t=(Panels.basis b t : I4→R4) := (coe_basisOfTopLeSpanOfCardEqFinrank ..).symm
  rw [eq]
  simp [combine,linearRow,Module.Basis.coord_apply,Finset.sum_apply,Finsupp.single_apply,mul_comm]

theorem row_ray (H : Checked b T) (w : Col) (t : I) (j : I4) :
    linearRow b (T.tag T.root) w (developedRay H t j)=
      zval b (zdot b w (cornerNum T t j))/T.denominator := by
  rw [dot_corner,row_apply,zval_dot,div_eq_mul_inv,Finset.sum_mul]
  simp only [div_eq_mul_inv,mul_assoc]

def lo (b : Bool) : ℤ := if b then 5744562 else 4582575
def boundsAt (b : Bool) (z : Z) : ℤ × ℤ :=
  (1000000*z.1+lo b*z.2,1000000*z.1+(lo b+1)*z.2)
def nonnegative (b : Bool) (z : Z) := 0≤(boundsAt b z).1 ∧ 0≤(boundsAt b z).2
def positive (b : Bool) (z : Z) := 0<(boundsAt b z).1 ∧ 0<(boundsAt b z).2

instance (b : Bool) (z : Z) : Decidable (nonnegative b z) := inferInstanceAs (Decidable (_ ∧ _))
instance (b : Bool) (z : Z) : Decidable (positive b z) := inferInstanceAs (Decidable (_ ∧ _))

private theorem brackets (b : Bool) :
    (lo b:ℝ)≤1000000*Real.sqrt (rad b) ∧ 1000000*Real.sqrt (rad b)≤(lo b:ℝ)+1 := by
  cases b <;> norm_num [lo,rad] <;> constructor <;> rw [mul_comm (1000000:ℝ)] <;>
    (first | apply (div_le_iff₀ (by norm_num : (0:ℝ)<1000000)).mp
           | apply (le_div_iff₀ (by norm_num : (0:ℝ)<1000000)).mp) <;>
    norm_num [Real.le_sqrt,Real.sqrt_le_left]

private theorem interpolate (b : Bool) (z : Z) :
    min ((boundsAt b z).1:ℝ) ((boundsAt b z).2:ℝ) ≤ 1000000*zval b z := by
  have h := brackets b
  simp only [boundsAt,Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_ofNat,zval]
  by_cases p : 0≤(z.2:ℝ)
  · apply (min_le_left ..).trans
    nlinarith only [mul_nonneg p (sub_nonneg.mpr h.1)]
  · apply (min_le_right ..).trans
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (lt_of_not_ge p).le (sub_nonneg.mpr h.2)]

theorem nonneg_sound {z : Z} (h : nonnegative b z) : 0≤zval b z := by
  have a : (0:ℝ)≤(boundsAt b z).1 := by exact_mod_cast h.1
  have c : (0:ℝ)≤(boundsAt b z).2 := by exact_mod_cast h.2
  linarith only [(le_min a c).trans (interpolate b z)]
theorem pos_sound {z : Z} (h : positive b z) : 0<zval b z := by
  have a : (0:ℝ)<(boundsAt b z).1 := by exact_mod_cast h.1
  have c : (0:ℝ)<(boundsAt b z).2 := by exact_mod_cast h.2
  linarith only [(lt_min a c).trans_le (interpolate b z)]

structure Bank (I : Type*) (k : ℕ) where
  row : Fin k → Col
  point : I → I4 → Col
  plus : I → ℕ
  minus : I → ℕ

def Bank.overlap {k : ℕ} (B : Bank I k) (u v : I) :=
  ((B.plus u &&& B.minus v) ||| (B.minus u &&& B.plus v))≠0

instance {k : ℕ} (B : Bank I k) (t u : I) : Decidable (B.overlap t u) := inferInstanceAs (Decidable (_ ≠ _))

structure Separated {k : ℕ} (b : Bool) (T : Atlas I) (B : Bank I k) : Prop where
  points : ∀ t j i, B.point t j i=cornerNum T t j i
  proper : ∀ w, ∃ i,positive b (B.row w i)
  width : ∀ t,B.plus t<2^k ∧ B.minus t<2^k
  sides : ∀ t (w : Fin k),
    ((B.plus t).testBit w.val → ∀ j, nonnegative b (zdot b (B.row w) (B.point t j))) ∧
    ((B.minus t).testBit w.val → ∀ j, nonnegative b (zscale (-1) (zdot b (B.row w) (B.point t j))))
  cover : ∀ t u,t≠u → B.overlap t u

private theorem nontrivial_row (b : Bool) (tag : I4) {w : Col}
    (pos : ∃ i,positive b (w i)) : linearRow b tag w≠0 := by
  obtain ⟨i,hi⟩ := pos
  let c (j : I4) : ℝ := if j=i then 1 else 0
  have h := row_apply b tag w c
  intro eq
  rw [eq] at h
  simp [c,mul_ite] at h
  exact (pos_sound hi).ne' h.symm

theorem separates {k : ℕ} {B : Bank I k} (H : Checked b T) (S : Separated b T B)
    {t u : I} (ne : t≠u) : ∃ L : R4 →ₗ[ℝ] ℝ, L≠0 ∧
      (∀ j,0≤L (developedRay H t j)) ∧ (∀ j,L (developedRay H u j)≤0) := by
  obtain ⟨i,bit⟩ := Nat.exists_testBit_of_ne_zero (S.cover t u ne)
  simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at bit
  have lim {x : ℕ} (lt : x<2^k) (set : x.testBit i=true) : i<k := by
    by_contra! bad
    have w := Nat.ge_two_pow_of_testBit set
    exact (not_le_of_gt lt) ((Nat.pow_le_pow_right (by decide : 0<2) bad).trans w)
  have d : 0<(T.denominator:ℝ) := by exact_mod_cast H.positive
  have plane (w : Fin k) : linearRow b (T.tag T.root) (B.row w)≠0 := nontrivial_row _ _ (S.proper w)
  have signs (v) (w : Fin k) (j : I4) :
      ((B.plus v).testBit w.val → 0≤linearRow b (T.tag T.root) (B.row w) (developedRay H v j)) ∧
      ((B.minus v).testBit w.val → linearRow b (T.tag T.root) (B.row w) (developedRay H v j)≤0) := by
    rw [row_ray,←funext (S.points v j)]
    refine ⟨fun a=>div_nonneg (nonneg_sound ((S.sides v w).1 a j)) d.le,fun a=>div_nonpos_of_nonpos_of_nonneg ?_ d.le⟩
    have neg := nonneg_sound ((S.sides v w).2 a j)
    rw [zval_scale] at neg
    norm_num at neg
    exact neg
  rcases bit with ⟨ta,ub⟩|⟨tb,ua⟩
  · let w : Fin k := ⟨i,lim (S.width t).1 ta⟩
    exact ⟨_,plane w,fun j=>(signs t w j).1 ta,fun j=>(signs u w j).2 ub⟩
  · let w : Fin k := ⟨i,lim (S.width t).2 tb⟩
    exact ⟨-linearRow b (T.tag T.root) (B.row w),neg_ne_zero.mpr (plane w),
      fun j=>neg_nonneg.mpr ((signs t w j).2 tb),fun j=>neg_nonpos.mpr ((signs u w j).1 ua)⟩

private theorem cone_side {v : I4→R4} (L : R4→ₗ[ℝ]ℝ) (h : ∀ j,0≤L (v j)) {x : R4}
    (inCone : x∈Panels.cone v) : 0≤L x := by
  obtain ⟨c,hc,rfl⟩ := inCone
  simp only [combine,map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_nonneg (fun i _=>mul_nonneg (hc i) (h i))

theorem interior_disjoint {k : ℕ} {B : Bank I k} (H : Checked b T) (S : Separated b T B)
    {t u : I} (ne : t≠u) :
    Disjoint (interior (Panels.cone (developedRay H t))) (interior (Panels.cone (developedRay H u))) := by
  obtain ⟨L,proper,pos,neg⟩ := separates H S ne
  apply Set.disjoint_left.mpr
  intro x hx hy
  have incl : Panels.cone (developedRay H t) ∩ Panels.cone (developedRay H u) ⊆
      (LinearMap.ker L : Set R4) := by
    intro v hv
    have a := cone_side L pos hv.1
    have n := cone_side (-L) (fun j=>neg_nonneg.mpr (neg j)) hv.2
    exact le_antisymm (neg_nonneg.mp n) a
  have mid : x∈interior (Panels.cone (developedRay H t) ∩ Panels.cone (developedRay H u)) := by
    rw [interior_inter]; exact ⟨hx,hy⟩
  have h := interior_mono incl mid
  have top := (LinearMap.ker L).eq_top_of_nonempty_interior' ⟨x,h⟩
  exact proper (LinearMap.ker_eq_top.mp top)

end
end SquareHex.MixedMoves.Template
#print axioms SquareHex.MixedMoves.Template.separates
#print axioms SquareHex.MixedMoves.Template.interior_disjoint
