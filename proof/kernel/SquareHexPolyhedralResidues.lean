import SquareHexOrbitDevelopment
import KleinPatchCharts

/-! Produce the local input for global development from measured finite
Klein halfspace patches. Repeated frames may use a common geometric
representative, but their permitted gluing paths are checked separately. -/
namespace SquareHex.Residue
open Census.Geometry Census.PieceGluing SquareHex.Development SquareHex.Patch Set
noncomputable section
variable {I A W : Type*} [Finite A] [Finite W]

/-- A finite residue on a physical window. Distinct geometric chambers
have disjoint interiors. The named label set may contain repeated frames;
both directions of the seams identifying each repeat must be witnessed. -/
structure Geometry (D : I → Set Point) (adj : I → I → Prop) (root : I) (p : Point)
    (rows : Data A W Triple) where
  labels : Finset I
  base : root ∈ labels
  source : A → labels
  owner : labels → A
  ordinary : ∀ a, owner (source a)=a
  window : Set Point
  opens : IsOpen window
  here : p ∈ window
  physical : ∀ j : labels, ∀ x ∈ window, x ∈ D j.val ↔ flat x ∈ atom rows (owner j)
  atCenter : ∀ j : labels, flat p ∈ atom rows (owner j)
  closedLabels : ∀ j ∈ labels, ∀ k, (adj j k ∨ adj k j) → p ∈ D k → k ∈ labels
  copies : ∀ j : labels, ∀ x ∈ window, x ∈ D j.val →
    Gallery D adj x j.val (source (owner j)).val ∧ Gallery D adj x (source (owner j)).val j.val
  full : ∀ a, (interior (atom rows a)).Nonempty
  separated : ∀ a b, (interior (atom rows a) ∩ interior (atom rows b)).Nonempty → a=b
  proper : ∀ i, ∃ z, rows.wall i z ≠ 0
  distinct : ∀ i j, i ≠ j → ∃ z, rows.wall i z=0 ∧ rows.wall j z≠0
  facets : ∀ a j, rows.uses a j → 0 < sideValue rows a j (flat p) ∨
    seamAt rows (fun u v => adj (source u).val (source v).val) a j

/-- Neither local coverage nor local single-sheetedness is a hypothesis.
Both follow from the finite side tests and the paths joining duplicate
labels. No assumption concerns the placement of nonadjacent distant labels. -/
def star_of_geometry {D : I → Set Point} {adj : I → I → Prop} {root : I} {p : Point}
    {rows : Data A W Triple} (M : Geometry D adj root p rows) : Star D adj root p := by
  classical
  let J := {q : A × W // rows.uses q.1 q.2 ∧ 0 < sideValue rows q.1 q.2 (flat p)}
  let U : Set Triple := (interior (body rows)) ∩ ⋂ q : J, {y | 0 < sideValue rows q.val.1 q.val.2 y}
  have center : flat p ∈ U := by
    refine ⟨star_neighborhood rows _ ⟨M.owner ⟨root,M.base⟩,M.atCenter _,M.full _⟩ M.proper M.distinct
      (fun a i h => (M.facets a i h).imp id (fun ⟨b,_,use,opp,face⟩ => ⟨b,use,opp,face⟩)),
      mem_iInter.mpr (fun q => q.property.2)⟩
  have op : IsOpen U := isOpen_interior.inter (isOpen_iInter_of_finite (fun q : J =>
    isOpen_lt continuous_const (sideValue rows q.val.1 q.val.2).continuous_of_finiteDimensional))
  refine {
    labels := M.labels
    root := M.base
    incident := fun j hj => (M.physical ⟨j,hj⟩ p M.here).mpr (M.atCenter _)
    complete := M.closedLabels
    window := M.window ∩ flat ⁻¹' U
    openWindow := M.opens.inter (op.preimage flatContinuous)
    center := ⟨M.here,center⟩
    covers := ?_
    galleries := ?_ }
  · intro y hy
    obtain ⟨a,ha⟩ := mem_iUnion.mp (interior_subset hy.2.1)
    exact ⟨(M.source a).val,(M.source a).property,(M.physical _ _ hy.1).mpr (by simpa only [M.ordinary] using ha)⟩
  · intro y hy j hj k hk jy ky
    let a : M.labels := ⟨j,hj⟩
    let b : M.labels := ⟨k,hk⟩
    let pair := fun u v => adj (M.source u).val (M.source v).val
    let yc : U := ⟨flat y,hy.2⟩
    have path := fiber_gallery rows U pair yc M.full M.separated M.proper M.distinct
      (fun v i use => (M.facets v i use).imp (fun on => mem_iInter.mp hy.2.2 (⟨(v,i),use,on⟩ : J)) id)
      ((M.physical a y hy.1).mp jy) ((M.physical b y hy.1).mp ky)
    have translate {u v} (path : Gallery (patchIn rows U) pair yc u v) :
        Gallery D adj y (M.source u).val (M.source v).val := by
      induction path with
      | stay => exact .stay _
      | cross h1 h2 edge =>
        exact .cross ((M.physical _ _ hy.1).mpr ((M.ordinary _) ▸ h1))
          ((M.physical _ _ hy.1).mpr ((M.ordinary _) ▸ h2)) edge
      | join _ _ e f => exact e.join f
    exact (M.copies a y hy.1 jy).1.join ((translate path).join (M.copies b y hy.1 ky).2)

/-- Finite halfspace and side-generator form of the global development
theorem. The number of distinct geometric chambers and walls can vary
with the stratum of the compact root polyhedron. -/
def global_of_geometry {G : Type*} [Group G] (R : SquareHex.Orbit.Representation G)
    (Q : Set Point) (compact : IsCompact Q) (connected : IsPreconnected Q) (root : Q)
    (s : Finset G) (generate : ∀ g : G, ∃ w : List G, (∀ t ∈ w, t ∈ s) ∧ w.prod=g)
    (seams : ∀ a ∈ s, (Q ∩ SquareHex.Orbit.domain R Q a).Nonempty)
    {C J : Point → Type*} [∀ p, Finite (C p)] [∀ p, Finite (J p)]
    (localData : ∀ p ∈ Q, ∃ rows : Data (C p) (J p) Triple, Nonempty
      (Geometry (SquareHex.Orbit.domain R Q) (SquareHex.Orbit.adjacent s) 1 p rows)) :
    Space (SquareHex.Orbit.domain R Q) (SquareHex.Orbit.adjacent s) ≃ₜ Point :=
  SquareHex.Orbit.develop_orbit R Q compact connected root s generate seams fun p hp => by
    obtain ⟨_,⟨data⟩⟩ := localData p hp
    exact ⟨star_of_geometry data⟩

end
end SquareHex.Residue
#print axioms SquareHex.Residue.star_of_geometry
#print axioms SquareHex.Residue.global_of_geometry
