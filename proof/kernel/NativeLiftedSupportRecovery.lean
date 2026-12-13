import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

/-! Uniqueness of a full-dimensional supported subdivision in a real chart. -/
namespace SquareHex.LiftedSupport
open Set Filter AffineMap
open scoped Topology
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- The points where the affine roof meets the prescribed heights. -/
def contact (sites : Set E) (height : E → ℝ) (roof : E →ᵃ[ℝ] ℝ) : Set E :=
  {x | x ∈ sites ∧ roof x = height x}

def cell (sites : Set E) (height : E → ℝ) (roof : E →ᵃ[ℝ] ℝ) : Set E :=
  convexHull ℝ (contact sites height roof)

def supports (sites : Set E) (height : E → ℝ) (roof : E →ᵃ[ℝ] ℝ) : Prop :=
  ∀ x ∈ sites, height x ≤ roof x

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
private theorem compare {sites : Set E} {h : E → ℝ} {f g : E →ᵃ[ℝ] ℝ}
    (hg : supports sites h g) {x : E} (hx : x ∈ cell sites h f) : f x ≤ g x := by
  have convex : Convex ℝ {y : E | f y ≤ g y} := by
    convert (convex_Iic (0 : ℝ)).affine_preimage (f-g) using 1
    ext z
    simp
  apply convexHull_min (s:=(contact sites h f)) (t:={y | f y ≤ g y}) _ convex hx
  rintro y ⟨hy,ey⟩
  change f y ≤ g y
  rw [ey]
  exact hg y hy

private theorem interior_touch {U : Set E} {x : E} (hx : x ∈ interior U)
    {f g : E →ᵃ[ℝ] ℝ} (le : ∀ y ∈ U, f y ≤ g y) (eq : f x = g x) : f=g := by
  ext y
  have all (z : E) : f z ≤ g z := by
    have ev : ∀ᶠ (t : ℝ) in 𝓝[>] 0, lineMap x z t ∈ U :=
      lineMap_continuous.continuousWithinAt.eventually_mem
        (by simpa using mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨t,inside,ht⟩ := (ev.and (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
    have v := le _ inside
    rw [f.apply_lineMap,g.apply_lineMap,lineMap_apply_ring',lineMap_apply_ring',eq] at v
    have ht' : 0<t := ht
    have dif : f z-g x ≤ g z-g x := (mul_le_mul_iff_right₀ ht').mp (le_of_add_le_add_right v)
    linarith
  apply le_antisymm (all y)
  have v := all (lineMap x y (-1:ℝ))
  rw [f.apply_lineMap,g.apply_lineMap,lineMap_apply_ring',lineMap_apply_ring',eq] at v
  linarith

/-- If a contact polytope has interior and its interior meets another
contact polytope, their two global supporting affine functions coincide.
The point of contact need not be in the interior of the second polytope. -/
theorem roof_unique {sites : Set E} {h : E → ℝ} {f g : E →ᵃ[ℝ] ℝ}
    (hf : supports sites h f) (hg : supports sites h g)
    {x : E} (inside : x ∈ interior (cell sites h f)) (hit : x ∈ cell sites h g) : f=g :=
  interior_touch inside (fun _ y => compare hg y)
    (le_antisymm (compare hg (interior_subset inside)) (compare hf hit))

/-- Any covering by full-dimensional supported cells equals the family
of all full-dimensional support cells of the unlabelled lifted vertices. -/
theorem recover {I : Type*} {sites : Set E} {h : E → ℝ} (roofs : I → E →ᵃ[ℝ] ℝ)
    (valid : ∀ i, supports sites h (roofs i))
    (solid : ∀ i, (interior (cell sites h (roofs i))).Nonempty)
    (cover : convexHull ℝ sites ⊆ ⋃ i, cell sites h (roofs i)) :
    range (fun i => cell sites h (roofs i)) =
      {B | ∃ f, supports sites h f ∧ (interior B).Nonempty ∧ B = cell sites h f} := by
  ext B
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨roofs i, valid i, solid i, rfl⟩
  · rintro ⟨f,hf,nonempty,rfl⟩
    obtain ⟨x,inside⟩ := nonempty
    have sub : cell sites h f ⊆ convexHull ℝ sites :=
      convexHull_mono (fun _ hx => hx.1)
    obtain ⟨i,hit⟩ := mem_iUnion.mp (cover (sub (interior_subset inside)))
    exact ⟨i,by rw [roof_unique hf (valid i) inside hit]⟩

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
private theorem centroid_zeros {A : Finset E} (ne : A.Nonempty) (d : E →ᵃ[ℝ] ℝ)
    (pos : ∀ v ∈ A, 0 ≤ d v) (zero : d (A.centroid ℝ id) = 0) :
    ∀ v ∈ A, d v = 0 := by
  let w := A.centroidWeights ℝ
  have hw : A.sum w = 1 := A.sum_centroidWeights_eq_one_of_nonempty ℝ ne
  have hpos (v : E) : 0 < w v := by
    change 0 < (A.card : ℝ)⁻¹
    exact inv_pos.mpr (by exact_mod_cast ne.card_pos)
  change d (A.affineCombination ℝ id w) = 0 at zero
  rw [A.map_affineCombination id w hw d,affineCombination_eq_centerMass hw,
    A.centerMass_eq_of_sum_1 _ hw] at zero
  have z := (Finset.sum_eq_zero_iff_of_nonneg
    (fun v hv => mul_nonneg (hpos v).le (pos v hv))).mp zero
  exact fun v hv => (mul_eq_zero.mp (z v hv)).resolve_left (hpos v).ne'

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
/-- Every nonempty contact set, including one of lower dimension, is
contained in a covering cell's contact set. The centroid supplies a
single covered point at which every nonnegative vertex gap must vanish. -/
theorem contact_cofinal {I : Type*} {S : Set E} {h : E → ℝ}
    (finite : S.Finite) (roofs : I → E →ᵃ[ℝ] ℝ) (valid : ∀ i, supports S h (roofs i))
    (cover : convexHull ℝ S ⊆ ⋃ i, cell S h (roofs i))
    {f : E →ᵃ[ℝ] ℝ} (hf : supports S h f) (ne : (contact S h f).Nonempty) :
    ∃ i, contact S h f ⊆ contact S h (roofs i) := by
  classical
  have small : (contact S h f).Finite := finite.subset (fun _ v => v.1)
  let A := small.toFinset
  have Aeq : (A : Set E) = contact S h f := small.coe_toFinset
  have nA : A.Nonempty := by simpa [A] using ne
  let x := A.centroid ℝ id
  have inside : x ∈ cell S h f := by
    unfold cell
    rw [← Aeq]
    exact A.centroid_mem_convexHull nA
  obtain ⟨i,hit⟩ := mem_iUnion.mp (cover (convexHull_mono (fun _ v => v.1) inside))
  have eq := le_antisymm (compare (valid i) inside) (compare hf hit)
  let d := roofs i-f
  have pos : ∀ v ∈ A, 0 ≤ d v := by
    intro v hv
    have e : v ∈ contact S h f := Aeq ▸ hv
    exact sub_nonneg.mpr (e.2.symm ▸ valid i v e.1)
  have z : d x = 0 := sub_eq_zero.mpr eq.symm
  refine ⟨i,fun v hv => ⟨hv.1,?_⟩⟩
  have e := centroid_zeros nA d pos z v (show v ∈ (A : Set E) by rwa [Aeq])
  exact (sub_eq_zero.mp e).trans hv.2

end SquareHex.LiftedSupport
#print axioms SquareHex.LiftedSupport.contact_cofinal
#print axioms SquareHex.LiftedSupport.roof_unique
#print axioms SquareHex.LiftedSupport.recover
