import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Supporting faces of the finite lifted site hull of a wall arrangement.
The input walls are affine in the Klein chart; the lifted sites live in a
separate real vector space. No assumption on the hull's affine dimension. -/
namespace SquareHex.Zone
open Set
variable {I E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℝ V]

def positive (P : Set E) (f : I → E →ᵃ[ℝ] ℝ) : Set E :=
  {x | x ∈ P ∧ ∀ i, 0 < f i x}

def weak (P : Set E) (f : I → E →ᵃ[ℝ] ℝ) : Set E :=
  {x | x ∈ P ∧ ∀ i, 0 ≤ f i x}

/-- A feasible strict sign vector is incident to exactly the sites
satisfying its weak inequalities. This includes boundary sites of P. -/
theorem chamber_closure {P : Set E} (closed : IsClosed P) (cv : Convex ℝ P)
    (f : I → E →ᵃ[ℝ] ℝ) (feasible : (positive P f).Nonempty) :
    closure (positive P f) = weak P f := by
  have hclosed : IsClosed (weak P f) := by
    have eq : weak P f = P ∩ ⋂ i, {x | 0 ≤ f i x} := by ext; simp [weak]
    rw [eq]
    exact closed.inter (isClosed_iInter fun i => isClosed_le continuous_const
      (f i).continuous_of_finiteDimensional)
  have sub : positive P f ⊆ weak P f := fun _ hx => ⟨hx.1, fun i => (hx.2 i).le⟩
  apply Subset.antisymm (closure_minimal sub hclosed)
  obtain ⟨a,ha⟩ := feasible
  intro x hx
  apply closure_mono (s := openSegment ℝ a x) _ (segment_subset_closure_openSegment
    (right_mem_segment ℝ a x))
  intro y hy
  refine ⟨cv.segment_subset ha.1 hx.1 (openSegment_subset_segment _ _ _ hy), ?_⟩
  rw [openSegment_eq_image_lineMap] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  intro i
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (ha.2 i))
    (mul_nonneg ht.1.le (hx.2 i))

def oriented (e : Bool) (f : E →ᵃ[ℝ] ℝ) : E →ᵃ[ℝ] ℝ := if e then f else -f

noncomputable def site [Fintype I] (origin : V) (b : ℝ) (n : I → V) (s : I → Bool) : V :=
  origin + ∑ i, (if s i then b else -b) • n i

/-- Defect from the common upper envelope. Each summand is nonnegative;
it vanishes precisely on the closed side chosen by that sign. -/
private def loss (b u : ℝ) (s : Bool) := b * |u| - (if s then b else -b) * u

private theorem loss_nonneg {b : ℝ} (hb : 0 < b) (u : ℝ) (s : Bool) : 0 ≤ loss b u s := by
  cases s
  · simp only [loss, Bool.false_eq_true, if_false, neg_mul, sub_neg_eq_add, ← mul_add]
    exact mul_nonneg hb.le (by linarith [neg_le_abs u])
  · simp only [loss, if_true, ← mul_sub]
    exact mul_nonneg hb.le (sub_nonneg.mpr (le_abs_self u))

private theorem loss_zero {b : ℝ} (hb : 0 < b) (u : ℝ) (s : Bool) :
    loss b u s = 0 ↔ 0 ≤ (if s then u else -u) := by
  cases s
  · simp only [loss, Bool.false_eq_true, if_false, neg_mul, sub_neg_eq_add, ← mul_add,
      mul_eq_zero, hb.ne', false_or, add_eq_zero_iff_eq_neg, abs_eq_neg_self, neg_nonneg]
  · simp only [loss, if_true, ← mul_sub, mul_eq_zero, hb.ne', false_or, sub_eq_zero, abs_eq_self]

section Support
variable [Fintype I] (origin : V) {b : ℝ} (hb : 0 < b) (n : I → V) (L : V →ₗ[ℝ] ℝ)

def height (b : ℝ) (origin : V) (n : I → V) (L : V →ₗ[ℝ] ℝ) :=
  L origin + ∑ i, b * |L (n i)|

private theorem deficit (s : I → Bool) :
    height b origin n L - L (site origin b n s) = ∑ i, loss b (L (n i)) (s i) := by
  simp only [height, site, loss, map_add, map_sum, map_smul, smul_eq_mul, Finset.sum_sub_distrib]
  ring

include hb

theorem site_le (s : I → Bool) : L (site origin b n s) ≤ height b origin n L := by
  have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => loss_nonneg hb (L (n i)) (s i))
  linarith [deficit (b := b) origin n L s]

theorem site_eq_iff (s : I → Bool) :
    L (site origin b n s) = height b origin n L ↔
      ∀ i, 0 ≤ (if s i then L (n i) else -L (n i)) := by
  rw [← sub_eq_zero, ← neg_sub, neg_eq_zero, deficit, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => loss_nonneg hb (L (n i)) (s i))]
  simp [loss_zero hb]

end Support

/-- If a linear height is bounded by c on the generators, slicing their
convex hull at c gives exactly the hull of the equality generators. -/
theorem slice_hull (S : Set V) (L : V →ₗ[ℝ] ℝ) (c : ℝ) (bound : ∀ v ∈ S, L v ≤ c) :
    convexHull ℝ S ∩ {v | L v = c} = convexHull ℝ (S ∩ {v | L v = c}) := by
  let face := convexHull ℝ (S ∩ {v | L v = c})
  have eqface : ∀ v ∈ face, L v = c := by
    apply convexHull_min (fun _ h => h.2)
    exact (convex_singleton c).linear_preimage L
  have small : S ⊆ {v | L v < c} ∪ face := by
    intro v hv
    rcases (bound v hv).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr (subset_convexHull ℝ _ ⟨hv,h⟩)
  have cv : Convex ℝ ({v | L v < c} ∪ face) := by
    rw [convex_iff_forall_pos]
    intro x hx y hy a d ha hd had
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (((convex_Iio c).linear_preimage L) hx hy ha.le hd.le had)
    · left; change L (a • x + d • y) < c
      change L x < c at hx
      simp only [map_add, map_smul, smul_eq_mul, eqface _ hy]
      nlinarith [mul_lt_mul_of_pos_left hx ha, congrArg (· * c) had]
    · left; change L (a • x + d • y) < c
      change L y < c at hy
      simp only [map_add, map_smul, smul_eq_mul, eqface _ hx]
      nlinarith [mul_lt_mul_of_pos_left hy hd, congrArg (· * c) had]
    · exact Or.inr ((convex_convexHull ℝ _) hx hy ha.le hd.le had)
  refine Subset.antisymm (fun v hv => ?_) (fun v hv => ⟨convexHull_mono inter_subset_left hv, eqface _ hv⟩)
  rcases convexHull_min small cv hv.1 with h | h
  · exact False.elim ((ne_of_lt h) hv.2)
  · exact h

/-- The actual exposed slice at x consists of the convex hull of the
sites of exactly the chambers incident to x. The feasible signs below
are computed from P and the walls, with no assumed incidence table. -/
theorem incident_site_hull [Fintype I] {P : Set E} (closed : IsClosed P) (cv : Convex ℝ P)
    (f : I → E →ᵃ[ℝ] ℝ) (origin : V) {b : ℝ} (hb : 0 < b) (n : I → V)
    (x : E) (hx : x ∈ P) (L : V →ₗ[ℝ] ℝ) (atWall : ∀ i, L (n i) = f i x) :
    let ch := fun s : I → Bool => positive P (fun i => oriented (s i) (f i))
    convexHull ℝ (site origin b n '' {s | (ch s).Nonempty}) ∩ {v | L v = height b origin n L} =
      convexHull ℝ (site origin b n '' {s | (ch s).Nonempty ∧ x ∈ closure (ch s)}) := by
  dsimp only
  rw [slice_hull]
  · congr 1
    ext v
    constructor
    · rintro ⟨⟨s,hs,rfl⟩,he⟩
      refine ⟨s, ⟨hs, ?_⟩, rfl⟩
      rw [chamber_closure closed cv _ hs]
      refine ⟨hx, fun i => ?_⟩
      have h := (site_eq_iff origin hb n L s).mp he i
      cases e : s i <;> simpa [oriented, e, atWall] using h
    · rintro ⟨s,⟨hs,hx'⟩,rfl⟩
      refine ⟨⟨s,hs,rfl⟩, (site_eq_iff origin hb n L s).mpr (fun i => ?_)⟩
      rw [chamber_closure closed cv _ hs] at hx'
      have h := hx'.2 i
      cases e : s i <;> simpa [oriented, e, atWall] using h
  · rintro _ ⟨s,_,rfl⟩
    exact site_le origin hb n L s

/-- Two different realized sign patterns have different lifted sites.
Only the first pattern needs an interior test point. -/
theorem sign_recovery [Fintype I] (origin : V) {b : ℝ} (hb : 0 < b)
    (n : I → V) (L : V →ₗ[ℝ] ℝ) (s t : I → Bool)
    (strict : ∀ i, 0 < (if s i then L (n i) else -L (n i)))
    (same : site origin b n s = site origin b n t) : s = t := by
  have best := (site_eq_iff origin hb n L s).mpr (fun i => (strict i).le)
  rw [same] at best
  have ht := (site_eq_iff origin hb n L t).mp best
  funext i
  have a := strict i
  have d := ht i
  cases h : s i <;> cases h' : t i <;> simp_all <;> linarith

/-- First-hit uniqueness. Two negative supporting planes of the same
finite lift hull cannot present different points on one positive ray. -/
theorem visible_ray_unique (S : Set V) (L M : V →ₗ[ℝ] ℝ) {p q : V}
    (hp : p ∈ convexHull ℝ S) (hq : q ∈ convexHull ℝ S)
    (lp : ∀ v ∈ S, L v ≤ L p) (mq : ∀ v ∈ S, M v ≤ M q)
    (negativeL : L p < 0) (negativeM : M q < 0) {a : ℝ}
    (ray : p = a • q) : p = q := by
  have bound (f : V →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ v ∈ S, f v ≤ c) :
      convexHull ℝ S ⊆ {v | f v ≤ c} := convexHull_min h ((convex_Iic c).linear_preimage f)
  have lq : L q ≤ L p := bound L _ lp hq
  have mp : M p ≤ M q := bound M _ mq hp
  have nq := lt_of_le_of_lt lq negativeL
  rw [ray, map_smul, smul_eq_mul] at lq mp
  have ha : a = 1 := le_antisymm
    (le_of_not_gt fun h => (not_lt_of_ge lq) (by nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr h) nq]))
    (le_of_not_gt fun h => (not_lt_of_ge mp) (by nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr h) negativeM]))
  simpa [ha] using ray

namespace Klein
abbrev Chart := Fin 3 → ℝ
abbrev Lift := ℝ × Chart

/-- Lorentz pairing with the homogeneous Klein representative (1,x). -/
noncomputable def observer (x : Chart) : Lift →ₗ[ℝ] ℝ where
  toFun v := -v.1 + ∑ i, x i * v.2 i
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' c v := by
    simp [Finset.mul_sum, mul_left_comm, smul_eq_mul, mul_add]

noncomputable def wall (n : Lift) : Chart →ᵃ[ℝ] ℝ :=
  let spatial : Chart →ₗ[ℝ] ℝ := {
    toFun := fun x => ∑ i, x i * n.2 i
    map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intro c x; simp [smul_eq_mul, Finset.mul_sum, mul_assoc] }
  AffineMap.const ℝ Chart (-n.1) + spatial.toAffineMap

/-- Specialization to actual Klein coordinates and Lorentz lifts in
signature (-,+,+,+). The cone over a compact Klein polytope need not be
chosen and no global Delaunay/tessellation assumption is made. -/
theorem exposed_chambers [Fintype I] {P : Set Chart} (closed : IsClosed P) (cv : Convex ℝ P)
    (n : I → Lift) (origin : Lift) {b : ℝ} (hb : 0 < b) (x : Chart) (hx : x ∈ P) :
    let ch := fun s : I → Bool => positive P (fun i => oriented (s i) (wall (n i)))
    convexHull ℝ (site origin b n '' {s | (ch s).Nonempty}) ∩
        {v | observer x v = height b origin n (observer x)} =
      convexHull ℝ (site origin b n '' {s | (ch s).Nonempty ∧ x ∈ closure (ch s)}) :=
  incident_site_hull closed cv (fun i => wall (n i)) origin hb n x hx (observer x) (fun _ => rfl)

end Klein

end SquareHex.Zone
#print axioms SquareHex.Zone.chamber_closure
#print axioms SquareHex.Zone.incident_site_hull
#print axioms SquareHex.Zone.sign_recovery
#print axioms SquareHex.Zone.visible_ray_unique
#print axioms SquareHex.Zone.Klein.exposed_chambers
