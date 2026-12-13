import NativePhysicalPresentation
import MixedNativeFiniteQuotient

/-! Pass from a family of physical H-polyhedra to the congruence test.
The two mixed metrics still require exclusion of a truncated-octahedron
block. This is independent of constructing the native facet presentation. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation
open SquareHex.NativeSites SquareHex.NativeSites.Physical FreeInventory.Variable.Polygon
open KleinFans Template Internal Marked
noncomputable section
variable {I J : Type*} {b : Bool}

def bodyFamily (B : I→Set Triple) := range (fun i=>flat ⁻¹' B i)

structure PhysicalTiling (q : ℝ) (B : I→Set Triple) : Prop where
  cells : ∀ i,PhysicalCell q (B i)
  cover : ∀ p : Point,∃ i,flat p∈B i
  locallyFinite : ∀ D : Set Triple,IsCompact D → D⊆ball → {K : Set Triple | K∈range B ∧ (K∩D).Nonempty}.Finite
  faces : ∀ i j,B i≠B j → IsExtreme ℝ (B i) (B i∩B j)
  interiors : ∀ i j,B i≠B j → Disjoint (interior (B i)) (interior (B j))
  vertexTransitive : ∀ p z : Point,(∃ i,flat p∈(B i).extremePoints ℝ) → (∃ j,flat z∈(B j).extremePoints ℝ) →
    ∃ g : GroupOfMotions,push g (bodyFamily B)=bodyFamily B ∧ g.val p=z

variable {B : I→Set Triple} {D : J→Set Triple}
def measured (X : PhysicalTiling (length b) B) (i : I) := physicalMeasure (edge_positive b) (X.cells i)

private theorem raw_set (X : PhysicalTiling (length b) B) (i : I) :
    nativeBody (measured X i).native=B i := (physical_measure_spec (edge_positive b) (X.cells i)).1
private theorem set_eq (X : PhysicalTiling (length b) B) (i : I) : (measured X i).body=flat ⁻¹' B i :=
  congrArg (fun K=>flat ⁻¹' K) (raw_set X i)

theorem original_bodies (X : PhysicalTiling (length b) B) : bodies (measured X)=bodyFamily B :=
  congrArg range (funext (set_eq X))

private theorem distinct (X : PhysicalTiling (length b) B) {i j : I} (ne : (measured X i).body≠(measured X j).body) :
    B i≠B j := fun e=>ne ((set_eq X i).trans ((congrArg (fun K=>flat ⁻¹' K) e).trans (set_eq X j).symm))

theorem original_faces (X : PhysicalTiling (length b) B) : NativeFaces (measured X) ∧ InteriorSeparated (measured X) := by
  constructor
  · intro i j ne; rw [raw_set,raw_set]; exact X.faces _ _ (distinct X ne)
  · intro i j ne; unfold carrier; rw [raw_set,raw_set]; exact X.interiors _ _ (distinct X ne)

theorem original_incidence (X : PhysicalTiling (length b) B) : NativeCompactIncidence (measured X) ∧
    (∀ p : Point,∃ A∈bodies (measured X),p∈A) := by
  constructor
  · intro K compact ballK
    apply ((X.locallyFinite _ compact ballK).image (fun C : Set Triple=>flat ⁻¹' C)).subset
    rintro _ ⟨⟨i,rfl⟩,p,mem,hit⟩
    change p∈(measured X i).body at mem
    change (measured X i).body∈_ 
    rw [set_eq X i] at mem ⊢
    exact ⟨B i,⟨mem_range_self i,flat p,mem,hit⟩,rfl⟩
  · intro p; obtain ⟨i,m⟩ := X.cover p
    exact ⟨_,mem_range_self i,(set_eq X i).symm ▸ m⟩

theorem original_vertex_transitivity (X : PhysicalTiling (length b) B) : NativeVertexTransitive (measured X) := by
  rintro p z ⟨i,m⟩ ⟨j,n⟩
  obtain ⟨g,carries,moves⟩ := X.vertexTransitive p z
    ⟨i,raw_set X i ▸ native_vertex_extreme _ m⟩ ⟨j,raw_set X j ▸ native_vertex_extreme _ n⟩
  refine ⟨⟨g,?_⟩,moves⟩; change push g (bodies (measured X))=_; rwa [original_bodies]

/-- The remaining mixed-palette restriction is the exclusion of a physical
third prototype, in the intrinsic subdivision computed from the bodies. -/
def ExcludesTrunc (X : PhysicalTiling (length b) B) := ∀ i A,A∈fullBlocks (measured X i).native (measured X i).anchor →
  ∀ g : Motion,g.toEquiv '' (flat ⁻¹' A)≠flat ⁻¹' prototypeBody .trunc (length b)

theorem original_palette (X : PhysicalTiling (length b) B) (mixed : ExcludesTrunc X) : palette b (measured X) :=
  palette_of_exclusion (fun i=>(physical_measure_spec (edge_positive b) (X.cells i)).2) mixed

def originalIncidence (X : PhysicalTiling (length b) B) (mx : ExcludesTrunc X) : FaceIncidence b (measured X) :=
  native_face_incidence (original_palette X mx) (original_incidence X).1 (original_incidence X).2
    (physical_ranked_intersections (original_faces X).1 (original_faces X).2)

def originalRoot (X : PhysicalTiling (length b) B) (mx : ExcludesTrunc X) : Frames b (measured X) :=
  (flags_cover (original_palette X mx) (original_incidence X).2 (flat origin) (kleinEquiv origin).property).choose

/-- Construct the full-group register and compare the original unordered
hyperbolic sets. Includes both orientations. No supplied register, atoms,
stabilizer, flag complex, or no-hidden hypothesis. -/
theorem physical_tilings_short_iff (X : PhysicalTiling (length b) B) (Y : PhysicalTiling (length b) D)
    (mx : ExcludesTrunc X) (my : ExcludesTrunc Y) :
    let h := originalIncidence X mx
    let k := originalIncidence Y my
    (∃ g,push g (bodyFamily B)=bodyFamily D) ↔ ∃ t : States b (measured Y),∃ ps,
      shortChecks (table h) (table k) (bit h) (bit k) (state (originalRoot X mx)) t ps := by
  rw [←original_bodies X,←original_bodies Y]
  exact native_cells_short_iff (original_palette X mx) (original_palette Y my)
    (original_incidence X).1 (original_incidence Y).1 (original_incidence X).2 (original_incidence Y).2
    (original_faces X).1 (original_faces Y).1 (original_faces X).2 (original_faces Y).2
    (originalRoot X mx) (originalRoot Y my) (original_vertex_transitivity X) (original_vertex_transitivity Y)

end
end SquareHex.MixedMoves.Canonical
#print axioms SquareHex.MixedMoves.Canonical.original_bodies
#print axioms SquareHex.MixedMoves.Canonical.original_faces
#print axioms SquareHex.MixedMoves.Canonical.original_incidence
#print axioms SquareHex.MixedMoves.Canonical.original_vertex_transitivity
#print axioms SquareHex.MixedMoves.Canonical.original_palette
#print axioms SquareHex.MixedMoves.Canonical.physical_tilings_short_iff
