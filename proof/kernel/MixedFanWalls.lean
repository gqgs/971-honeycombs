import MixedPhysicalTetrahedra

/-! Quotient proportional supporting equations before using the finite
polyhedral-star theorem. A geometric plane common to several flags occurs
once, even when different flags give it opposite orientations. -/
namespace SquareHex.MixedMoves.KleinFans
open Census Census.Projective Census.Geometry Census.Geometry.Orientation Set SquareHex.Patch
noncomputable section
variable {I : Type*} (P : I→Tetra)

abbrev Forms := R4 →ₗ[ℝ] ℝ
def lineOf (f : Forms) := Submodule.span ℝ ({f} : Set Forms)
def planeAt (y : I×I4) := lineOf ((P y.1).form y.2)
abbrev Planes := ↥(range (planeAt P))
def facet (t : I) (r : I4) : Planes P := ⟨_,mem_range_self (t,r)⟩
noncomputable instance [Finite I] : Finite (Planes P) := Set.finite_range _ |>.to_subtype

def owner (w : Planes P) := w.property.choose
def refRow (w : Planes P) := (P (owner P w).1).form (owner P w).2
private theorem line_ref (w : Planes P) : lineOf (refRow P w)=w.val := w.property.choose_spec

private theorem notzero (t : I) (r : I4) : (P t).form r≠0 := by
  intro eq
  have a := (P t).dual r r
  rw [eq,if_pos rfl] at a
  exact (P t).positive.ne' a.symm

private theorem scaling {L K : Forms} (same : lineOf L=lineOf K) :
    ∃ a : ℝ,a≠0 ∧ K=a • L := by
  obtain ⟨u,hu⟩ := Submodule.span_singleton_eq_span_singleton.mp same
  exact ⟨u.val,u.ne_zero,hu.symm⟩
private theorem same_line {L K : Forms} {a : ℝ} (nz : a≠0) (eq : K=a • L) : lineOf L=lineOf K :=
  Submodule.span_singleton_eq_span_singleton.mpr ⟨Units.mk0 a nz,eq.symm⟩

theorem factor (t : I) (r : I4) : ∃ a : ℝ,a≠0 ∧ refRow P (facet P t r)=a • (P t).form r :=
  scaling (line_ref P (facet P t r)).symm

def rows : Data I (Planes P) Triple where
  wall w := (refRow P w).toAffineMap.comp sectionMap
  uses t w := ∃ r, facet P t r=w
  side t w := decide (0<refRow P w (combine (fun _=>1) (P t).ray))

private theorem sign_at (t : I) (r : I4) {w : Planes P} {a : ℝ} (eq : refRow P w=a • (P t).form r) :
    (rows P).side t w=decide (0<a) := by
  change decide (_<_)=_
  rw [eq,LinearMap.smul_apply,(P t).evaluate,one_mul,smul_eq_mul]
  simp [(P t).positive]

theorem geometric_atom (t : I) : atom (rows P) t=cut (P t).ray := by
  have side (r : I4) (x : Triple) :
      0≤sideValue (rows P) t (facet P t r) x ↔ 0≤(P t).form r (sectionMap x) := by
    obtain ⟨a,nz,eq⟩ := factor P t r
    unfold sideValue SquareHex.Zone.oriented
    rw [sign_at P t r eq]
    change (0≤(if decide (0<a) then (refRow P _).toAffineMap.comp sectionMap
      else -((refRow P _).toAffineMap.comp sectionMap)) x) ↔ _
    rw [eq]
    by_cases h : 0<a
    · simp [h]
    · have neg : a<0 := lt_of_le_of_ne (not_lt.mp h) nz
      simp [h]
      exact ⟨fun le=>by by_contra! n; exact (not_lt_of_ge le) (mul_pos_of_neg_of_neg neg n),
        mul_nonpos_of_nonpos_of_nonneg neg.le⟩
  ext x
  change (∀ w,(∃ r,facet P t r=w) → 0≤sideValue (rows P) t w x) ↔ sectionMap x∈Panels.cone (P t).ray
  rw [(P t).halfspaces]
  exact ⟨fun h r=>(side r x).mp (h _ ⟨_,rfl⟩),fun h _ ⟨r,e⟩=>e ▸ (side r x).mpr (h r)⟩

theorem wall_zero (t : I) (r : I4) (z : Triple) :
    (rows P).wall (facet P t r) z=0 ↔ (P t).form r (sectionMap z)=0 := by
  obtain ⟨a,ne,eq⟩ := factor P t r
  change refRow P _ _=0 ↔ _
  rw [eq,LinearMap.smul_apply,smul_eq_mul,mul_eq_zero]; simp [ne]

theorem proper (w : Planes P) : ∃z,(rows P).wall w z≠0 := by
  let t := (owner P w).1
  let r := (owner P w).2
  refine ⟨Tetra.normalize ((P t).ray r),?_⟩
  change (P t).form r (sectionMap _ )≠0
  rw [Tetra.at_normalize ((P t).time r).ne',map_smul,(P t).dual,if_pos rfl,smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero ((P t).time r).ne') (P t).positive.ne'

theorem distinct (w k : Planes P) (ne : w≠k) :
    ∃z,(rows P).wall w z=0 ∧ (rows P).wall k z≠0 := by
  classical
  by_contra! bad
  let t := (owner P w).1
  let r := (owner P w).2
  let L := refRow P k
  have zero (j : I4) (hj : j≠r) : L ((P t).ray j)=0 := by
    let v := (P t).ray j
    have pos := ((P t).time j).ne'
    have on : (rows P).wall w (Tetra.normalize v)=0 := by
      change (P t).form r (sectionMap _)=0
      rw [Tetra.at_normalize pos,map_smul,(P t).dual,if_neg (Ne.symm hj),smul_zero]
    have atK := bad (Tetra.normalize v) on
    change L (sectionMap _)=0 at atK
    rw [Tetra.at_normalize pos,map_smul,smul_eq_mul,mul_eq_zero] at atK
    exact atK.resolve_left (inv_ne_zero pos)
  have eq := (P t).proportional r L zero
  have nz : L ((P t).ray r)/(P t).scale≠0 := by
    intro h; rw [h,zero_smul] at eq
    exact notzero P _ _ eq
  apply ne; apply Subtype.ext
  rw [←line_ref P w,←line_ref P k]
  exact same_line nz eq

theorem across_rows (t u : I) (r : I4) (A : (P t).Across (P u) r) :
    facet P t r=facet P u r ∧
    (rows P).side u (facet P t r)≠(rows P).side t (facet P t r) := by
  obtain ⟨a,neg,flip⟩ := A.flip
  have same : facet P t r=facet P u r := Subtype.ext (same_line neg.ne flip)
  refine ⟨same,?_⟩
  obtain ⟨c,nz,base⟩ := factor P u r
  have dest : refRow P (facet P t r)=c • (P u).form r := same.symm ▸ base
  have src : refRow P (facet P t r)=(c*a) • (P t).form r := by rw [dest,flip,smul_smul]
  rw [sign_at P u r dest,sign_at P t r src]
  rcases lt_or_gt_of_ne nz with n|p
  · simp [n.not_gt,mul_pos_of_neg_of_neg n neg]
  · simp [p,(mul_neg_of_pos_of_neg p neg).not_gt]

end
end SquareHex.MixedMoves.KleinFans
#print axioms SquareHex.MixedMoves.KleinFans.geometric_atom
#print axioms SquareHex.MixedMoves.KleinFans.distinct
#print axioms SquareHex.MixedMoves.KleinFans.across_rows
