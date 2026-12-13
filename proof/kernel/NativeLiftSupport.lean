import NativeBoundarySites

/-! Instantiate the exposed-hull theorem with walls recovered from one
native cell. Interior signed sums are candidate lifts; this file proves
unit normalization at all actual native vertices. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section
variable {I : Type*} [Finite I] (C : CellData I)

def wallForm (w : Walls C) : Triple →ᵃ[ℝ] ℝ :=
  -affineRow (fun j => (weight j : ℝ) * normal C w j)
def halfNormal (w : Walls C) := (1/2 : ℝ) • normal C w
def liftOrigin (anchor : Point) := unitLift anchor - signedSum C anchor
local instance : Fintype (Walls C) := Fintype.ofFinite _
def chamber (s : Walls C → Bool) : Set Triple :=
  SquareHex.Zone.positive (poly (fun i => affineRow (C.rows i))) (fun i => SquareHex.Zone.oriented (s i) (wallForm C i))
def chamberSite (anchor : Point) (s : Walls C → Bool) : R4 :=
  SquareHex.Zone.site (liftOrigin C anchor) 1 (halfNormal C) s
def signAt (p : Point) (i : Walls C) := decide (probe C i p < 0)

omit [Finite I] in
/-- At a physical observer the chart affine test is the negative
distance-cosine difference times a common strictly positive factor. -/
theorem wall_measure (w : Walls C) (p : Point) :
    wallForm C w (flat p) = -(probe C w p * radius p) := by
  change -(affineRow _ (flat p)) = _
  rw [row_at]; rfl

theorem actual_chamber {p : Point} (v : Vertex C p) : flat p ∈ chamber C (signAt C p) := by
  obtain ⟨i,f,Q,face,hp⟩ := v
  have inside : p ∈ facets C.rows i := face ▸ hull_contains _ hp
  refine ⟨inside.1,?_⟩
  intro j
  have off : probe C j p ≠ 0 := by
    -- A zero of this row would put a native vertex on the intrinsic
    -- bisector of its representative edge.
    unfold probe
    apply wall_off_vertices C _ ⟨i,f,Q,face,hp⟩
    exact (j.property.choose_spec.choose_spec).1
  by_cases neg : probe C j p < 0
  · simpa [signAt,neg,SquareHex.Zone.oriented,wall_measure] using
      (mul_neg_of_neg_of_pos neg (radius_pos p))
  · have pos := lt_of_le_of_ne (not_lt.mp neg) off.symm
    simpa [signAt,neg,SquareHex.Zone.oriented,wall_measure] using (mul_pos pos (radius_pos p))

theorem actual_site {anchor p : Point} (a : Vertex C anchor) (v : Vertex C p) :
    chamberSite C anchor (signAt C p) = unitLift p := by
  rw [native_vertex_sites C a v]
  have terms (i : Walls C) :
      (if signAt C p i then (1:ℝ) else -1) • halfNormal C i = contribution C i p := by
    by_cases neg : probe C i p<0 <;> simp [signAt,neg,halfNormal,contribution,smul_smul]
  unfold chamberSite SquareHex.Zone.site
  simp_rw [terms]
  change (unitLift anchor - signedSum C anchor)+signedSum C p = _
  abel

def observer (x : Triple) : R4 →ₗ[ℝ] ℝ :=
  (-2 : ℝ) • evalRow (fun j => (weight j:ℝ)*hom (vec x) j)

omit [Finite I] in
theorem observation (x : Triple) (w : Walls C) :
    observer x (halfNormal C w) = wallForm C w x := by
  simp [observer,halfNormal,wallForm,evalRow,linear,affineRow,Fin.sum_univ_four,weight,hom,four,vec,
    show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]
  ring

/-- For every point of the physical native polyhedron, including an
interior junction, this Lorentz support slice of the complete candidate
hull consists exactly of the hull of its incident chambers' sites. -/
theorem native_support (anchor : Point) (x : Triple) (inside : x ∈ poly (fun i => affineRow (C.rows i))) :
    convexHull ℝ (chamberSite C anchor '' {s | (chamber C s).Nonempty}) ∩
      {v | observer x v = SquareHex.Zone.height 1 (liftOrigin C anchor) (halfNormal C) (observer x)} =
    convexHull ℝ (chamberSite C anchor '' {s | (chamber C s).Nonempty ∧ x∈closure (chamber C s)}) := by
  have eq : poly (fun i => affineRow (C.rows i)) = ⋂ i, {z | affineRow (C.rows i) z ≤ 0} := by ext; simp [poly]
  have cv : Convex ℝ (poly (fun i => affineRow (C.rows i))) := eq ▸ convex_iInter
    (fun i => (convex_Iic (0:ℝ)).affine_preimage (affineRow (C.rows i)))
  exact SquareHex.Zone.incident_site_hull C.compact.isClosed cv (wallForm C) (liftOrigin C anchor)
    one_pos (halfNormal C) x inside (observer x) (observation C x)

end
end SquareHex.NativeSites

#print axioms SquareHex.NativeSites.wall_measure
#print axioms SquareHex.NativeSites.actual_chamber
#print axioms SquareHex.NativeSites.actual_site
#print axioms SquareHex.NativeSites.native_support
