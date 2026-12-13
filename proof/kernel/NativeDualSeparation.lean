import NativeDualBoundary
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! Tangential separation for the physical dual-cover argument. A
subspace perpendicular to a future timelike point is negative definite. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section

def dualRow (l : R4) : R4 := fun i => l i / (weight i : ℝ)
theorem dual_eval (l z : R4) : lor (dualRow l) z = evalRow l z := by
  change (∑ i : Fin 4, (weight i:ℝ)*dualRow l i*z i)=∑ i : Fin 4, l i*z i
  apply Finset.sum_congr rfl; intro i _
  have n : (weight i:ℝ) ≠ 0 := by unfold weight; split_ifs <;> norm_num
  dsimp [dualRow]; field_simp

private theorem spacelike {p : Point} {z : R4} (orth : lor z (unitLift p)=0) (ne : z≠0) : lor z z<0 := by
  let u : V := ⟨z 0,z 1,z 2⟩
  have score : lor z (unitLift p)*radius p=z 3-7*u.dot p.val := by
    simp [lor,evalRow,linear,unitLift,weight,hom,four,Fin.sum_univ_four,u,V.dot]
    field_simp [(radius_pos p).ne']; ring
  rw [orth,zero_mul] at score
  have diag : lor z z=(z 3)^2-7*u.dot u := by simp [lor,evalRow,linear,weight,Fin.sum_univ_four,u,V.dot]; ring
  have pos : 0<u.dot u := by
    by_contra! h; apply ne
    simp [u,V.dot] at h
    have a : z 0=0 := by nlinarith [sq_nonneg (z 0),sq_nonneg (z 1),sq_nonneg (z 2)]
    have b : z 1=0 := by nlinarith [sq_nonneg (z 0),sq_nonneg (z 1),sq_nonneg (z 2)]
    have c : z 2=0 := by nlinarith [sq_nonneg (z 0),sq_nonneg (z 1),sq_nonneg (z 2)]
    have d : z 3=0 := by simpa [u,V.dot,a,b,c] using score.symm
    funext i; fin_cases i <;> assumption
  have cs : (u.dot p.val)^2 ≤ u.dot u * p.val.dot p.val := by
    unfold V.dot
    nlinarith only [sq_nonneg (u.x*p.val.y-u.y*p.val.x),sq_nonneg (u.x*p.val.z-u.z*p.val.x),
      sq_nonneg (u.y*p.val.z-u.z*p.val.y)]
  rw [diag,show z 3=7*u.dot p.val by linarith only [score]]
  nlinarith only [cs,mul_pos pos (sub_pos.mpr p.property)]

/-- Project a target lift onto a spacelike normal subspace. This
projection has strictly negative pairing with the target whenever it
is nonzero. -/
theorem normal_projection (N : Submodule ℝ R4) (p : Point) (orth : ∀ z∈N, lor z (unitLift p)=0)
    (Y : R4) : ∃ V ∈ N, (∀ n∈N, lor n V=lor n Y) ∧ (V≠0 → lor V Y<0) := by
  let B : N →ₗ[ℝ] Module.Dual ℝ N := {
    toFun := fun v => (lor v.val).comp N.subtype
    map_add' := by intro a b; ext n; change lor (a.val+b.val) n.val=lor a.val n.val+lor b.val n.val
                   rw [lor_comm,map_add,lor_comm n.val a.val,lor_comm n.val b.val]
    map_smul' := by intro r a; ext n; change lor (r • a.val) n.val=r*lor a.val n.val
                    rw [lor_comm,map_smul,lor_comm n.val a.val]; rfl }
  have inj : Function.Injective B := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    have eq := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) v
    change lor v.val v.val=0 at eq
    apply Subtype.ext
    by_contra bad
    exact (spacelike (orth v.val v.property) bad).ne eq
  obtain ⟨v,rep⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq.symm)).mp inj
    ((lor Y).comp N.subtype)
  have e (n : R4) (hn : n∈N) : lor n v.val=lor n Y := by
    rw [lor_comm n,lor_comm n Y]
    exact LinearMap.congr_fun rep (⟨n,hn⟩ : N)
  exact ⟨v.val,v.property,e,fun ne => (e v.val v.property) ▸ spacelike (orth _ v.property) ne⟩

def raw (z : R4) : Triple →ᵃ[ℝ] ℝ := affineRow (fun j => (weight j:ℝ)*z j)
theorem raw_metric (p q : Point) : raw (unitLift q) (flat p)=radius p*pairing p q := by
  have h := score_metric p q
  change -2*raw (unitLift q) (flat p)=_ at h
  linarith

def tangent (v : R4) (x : Triple) : Triple := (v 0-v 3*x.1,v 1-v 3*x.2.1,v 2-v 3*x.2.2)
theorem tangent_row (l v : R4) (x : Triple) :
    (affineRow l).linear (tangent v x)=evalRow l v-v 3*affineRow l x := by
  simp [affineRow,tangent,evalRow,linear,Fin.sum_univ_four]; ring
theorem tangent_raw (l v : R4) (x : Triple) :
    (raw l).linear (tangent v x)=lor v l-v 3*raw l x := by
  rw [lor_comm v l]; exact tangent_row _ _ _

/-- A single step makes all inequalities strict when its direction
points strictly inward at the presently zero ones. -/
theorem strict_step {I : Type*} [Finite I] (f : I → Triple →ᵃ[ℝ] ℝ) (p d : Triple)
    (weak : ∀ i, 0≤f i p) (inc : ∀ i, f i p=0 → 0<(f i).linear d) : ∃ x, ∀ i, 0<f i x := by
  let U := ⋂ i : {i // f i p≠0}, {x | 0<f i.val x}
  have op : IsOpen U := isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (f i.val).continuous_of_finiteDimensional)
  have hp : p∈U := mem_iInter.mpr (fun i => (weak _).lt_of_ne i.property.symm)
  obtain ⟨z,zu,zs⟩ := mem_closure_iff.mp (segment_subset_closure_openSegment (left_mem_segment ℝ p (d+p))) U op hp
  refine ⟨z,fun i => ?_⟩
  by_cases h : f i p=0
  · obtain ⟨t,ht,rfl⟩ := openSegment_eq_image_lineMap ℝ p (d+p) ▸ zs
    have id : f i (d+p)=(f i).linear d := by change f i (d +ᵥ p)=_; rw [AffineMap.map_vadd,h]; simp
    rw [(f i).apply_lineMap,AffineMap.lineMap_apply_ring,h,id,mul_zero,zero_add]
    exact mul_pos ht.1 (inc i h)
  · exact mem_iInter.mp zu (⟨i,h⟩ : {i // f i p≠0})

/-- Separate a target outside the convex hull of a finite physical
shell by a Lorentz direction annihilating its lift and increasing all
shell scores strictly. -/
theorem separate_shell {S : Set Point} (fin : S.Finite) (y : Point)
    (outside : flat y∉convexHull ℝ (flat '' S)) :
    ∃ D : R4, lor D (unitLift y)=0 ∧ ∀ q∈S, 0<lor D (unitLift q) := by
  obtain ⟨L,b,low,hi⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (fin.image flat).isCompact_convexHull.isClosed outside
  let e1 : Triple := (1,0,0)
  let e2 : Triple := (0,1,0)
  let e3 : Triple := (0,0,1)
  let l := four (-L e1) (-L e2) (-L e3) (L (flat y))
  have obs (x : Triple) : affineRow l x=L (flat y)-L x := by
    have id : x=x.1 • e1+x.2.1 • e2+x.2.2 • e3 := by ext <;> simp [e1,e2,e3]
    have e := congrArg L id
    simp only [map_add,map_smul,smul_eq_mul] at e
    dsimp [affineRow,l,four]; linarith only [e]
  have physical (q : Point) : lor (dualRow l) (unitLift q)*radius q=L (flat y)-L (flat q) := by
    rw [dual_eval,←obs, row_at]; rfl
  refine ⟨dualRow l,?_,?_⟩
  · have h := physical y; rw [sub_self,mul_eq_zero] at h; exact h.resolve_right (radius_pos _).ne'
  · intro q hq
    have h := (low (flat q) (subset_convexHull ℝ _ (mem_image_of_mem flat hq))).trans hi
    exact pos_of_mul_pos_left ((physical q).symm ▸ sub_pos.mpr h) (radius_pos _).le

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.normal_projection
#print axioms SquareHex.NativeSites.separate_shell
