import KleinPatchCoverage
import PieceGluing

/-! Local single-sheet charts from finite affine polyhedra. The quotient
and the closed-pasting homeomorphism are from the fixed-metric census;
neither the covering nor the fiber galleries are assumed here. -/
namespace SquareHex.Patch
open Set
open Census.PieceGluing
variable {A I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (D : Data A I E)

omit [FiniteDimensional ℝ E] in
private theorem adheres {a : A} (full : (interior (atom D a)).Nonempty)
    {p : E} (hp : p ∈ atom D a) : p ∈ closure (interior (atom D a)) := by
  rw [(convex_atom D a).closure_interior_eq_closure_of_nonempty_interior full]
  exact subset_closure hp

/-- A finite star covers a neighborhood of p if every selected facet is
either strict at p or paired. No ball, solid-angle sum or local covering
is supplied. Only one full-dimensional incident chamber is needed to seed it. -/
theorem star_neighborhood [Finite A] [Finite I] (p : E)
    (anchor : ∃ a, p ∈ atom D a ∧ (interior (atom D a)).Nonempty)
    (proper : ∀ i, ∃ z, D.wall i z ≠ 0)
    (distinct : ∀ i j, i ≠ j → ∃ z, D.wall i z = 0 ∧ D.wall j z ≠ 0)
    (facets : ∀ a i, D.uses a i → 0 < sideValue D a i p ∨ paired D a i) :
    p ∈ interior (body D) := by
  let J := {q : A × I // D.uses q.1 q.2 ∧ 0 < sideValue D q.1 q.2 p}
  let R : J → Set E := fun q => {x | 0 < sideValue D q.val.1 q.val.2 x}
  let K := ⋂ q, R q
  have op : IsOpen K := isOpen_iInter_of_finite fun q => isOpen_lt continuous_const
    (sideValue D q.val.1 q.val.2).continuous_of_finiteDimensional
  have cv : Convex ℝ K := convex_iInter (fun q =>
    (convex_Ioi 0).affine_preimage (sideValue D q.val.1 q.val.2))
  have pk : p ∈ K := mem_iInter.mpr fun q => q.property.2
  obtain ⟨a,pa,full⟩ := anchor
  obtain ⟨x,xk,xa⟩ := mem_closure_iff.mp (adheres D full pa) K op pk
  have seed : (interior (body D) ∩ interior K).Nonempty :=
    ⟨x,interior_mono (subset_iUnion (atom D) a) xa,op.interior_eq.symm ▸ xk⟩
  have sub := covers_region D K cv seed proper distinct
    (fun c i ui => (facets c i ui).imp (fun h z hz =>
      ((mem_iInter.mp hz (⟨(c,i),ui,h⟩ : J)) : 0 < sideValue D c i z).le) id)
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (op.mem_nhds pk) sub)

omit [FiniteDimensional ℝ E] in
/-- A named neighbor along a whole facet. The label refers to a prescribed
seam. Summands never glue points with different physical coordinates. -/
def seamAt (adj : A → A → Prop) (a : A) (i : I) : Prop :=
  ∃ b, adj a b ∧ D.uses b i ∧ D.side b i ≠ D.side a i ∧
    ∀ z ∈ atom D a, D.wall i z = 0 → z ∈ atom D b

/-- The part of a chamber over the chosen coordinate domain. -/
def patchIn (U : Set E) (a : A) : Set U := {z | z.val ∈ atom D a}

/-- Every two chamber labels containing p are linked along actual facets
through p. The proof takes the reachable component and applies the
neighborhood theorem to that component alone. An omitted incident atom
would have interior in that neighborhood, contradicting separation. -/
theorem fiber_gallery [Finite A] [Finite I] (U : Set E) (adj : A → A → Prop) (p : U)
    (full : ∀ a, (interior (atom D a)).Nonempty)
    (separated : ∀ a b, (interior (atom D a) ∩ interior (atom D b)).Nonempty → a = b)
    (proper : ∀ i, ∃ z, D.wall i z ≠ 0)
    (distinct : ∀ i j, i ≠ j → ∃ z, D.wall i z = 0 ∧ D.wall j z ≠ 0)
    (facets : ∀ a i, D.uses a i → 0 < sideValue D a i p.val ∨ seamAt D adj a i)
    {a b : A} (pa : p.val ∈ atom D a) (pb : p.val ∈ atom D b) :
    Gallery (patchIn D U) adj p a b := by
  classical
  let reach := fun c => p.val ∈ atom D c ∧ Gallery (patchIn D U) adj p a c
  let T : Data {c // reach c} I E :=
    ⟨D.wall, fun c => D.uses c.val, fun c => D.side c.val⟩
  let root : {c // reach c} := ⟨a,pa,Gallery.stay _⟩
  have near : p.val ∈ interior (body T) := by
    apply star_neighborhood T p.val ⟨root,pa,full a⟩ proper distinct
    intro c i ui
    rcases facets c.val i ui with strict | ⟨d,edge,ud,opp,face⟩
    · exact Or.inl strict
    · by_cases plane : D.wall i p.val = 0
      · have pd := face _ c.property.1 plane
        let dest : {c // reach c} := ⟨d,pd,c.property.2.join (.cross c.property.1 pd edge)⟩
        exact Or.inr ⟨dest,ud,opp,face⟩
      · left
        have no : sideValue D c.val i p.val ≠ 0 := by
          cases h : D.side c.val i <;> simp [sideValue,SquareHex.Zone.oriented,h,plane]
        exact (c.property.1 i ui).lt_of_ne no.symm
  obtain ⟨x,xT,xb⟩ := mem_closure_iff.mp (adheres D (full b) pb) _ isOpen_interior near
  obtain ⟨c,hc⟩ := mem_iUnion.mp (interior_subset xT)
  obtain ⟨y,yb,yc⟩ := mem_closure_iff.mp (adheres D (full c.val) hc) _ isOpen_interior xb
  have same := separated c.val b ⟨y,yc,yb⟩
  exact same ▸ c.property.2

/-- The geometrically defined closed chamber pieces, glued only over
prescribed seams, are homeomorphic to the open convex target. The map
is the physical coordinate on representatives. Chamber interiors are
separated in this finite chart, not assumed to form a global tiling. -/
noncomputable def finite_chart [Finite A] [Finite I] (U : Set E) (op : IsOpen U) (cv : Convex ℝ U)
    (adj : A → A → Prop) (seed : (interior (body D) ∩ U).Nonempty)
    (full : ∀ a, (interior (atom D a)).Nonempty)
    (separated : ∀ a b, (interior (atom D a) ∩ interior (atom D b)).Nonempty → a = b)
    (proper : ∀ i, ∃ z, D.wall i z ≠ 0)
    (distinct : ∀ i j, i ≠ j → ∃ z, D.wall i z = 0 ∧ D.wall j z ≠ 0)
    (facets : ∀ a i, D.uses a i →
      (∀ z ∈ U, 0 < sideValue D a i z) ∨ seamAt D adj a i) :
    Space (patchIn D U) adj ≃ₜ U := by
  have covers := covers_region D U cv (by simpa [op.interior_eq] using seed) proper distinct
    (fun a i ui => (facets a i ui).imp (fun h z hz => (h z hz).le)
      (fun ⟨b,_,ub,opp,face⟩ => ⟨b,ub,opp,face⟩))
  exact chart (fun a => (closed_atom D a).preimage continuous_subtype_val)
    (locallyFinite_of_finite _) (fun z => by
      obtain ⟨a,ha⟩ := mem_iUnion.mp (covers z.property)
      exact ⟨a,ha⟩)
    (fun z _ _ => fiber_gallery D U adj z full separated proper distinct
      (fun a i ui => (facets a i ui).imp (fun h => h _ z.property) id))

end SquareHex.Patch
#print axioms SquareHex.Patch.star_neighborhood
#print axioms SquareHex.Patch.fiber_gallery
#print axioms SquareHex.Patch.finite_chart
