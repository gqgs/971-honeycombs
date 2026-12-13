import NativePhysicalFacetPlanes
import NativePhysicalPolygon

/-! A physical input is a compact full-dimensional finite intersection of
Klein halfspaces inside the ball. Only its actual two-dimensional supporting
sections must be regular of the common side length. No labelled native
facets, centers, edge incidence, strict inequalities or atoms are inputs. -/
namespace SquareHex.NativeSites.Physical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation
open FreeInventory.Variable FreeInventory.Variable.Polygon SquareHex.NativeWall
open SquareHex.NativeBelt SquareHex.Section SquareHex.MixedMoves.Canonical
noncomputable section

def sectionOn (K : Set Triple) (l : R4) : Set Point := {p | flat p∈K ∧ affineRow l (flat p)=0}

structure PhysicalCell (q : ℝ) (K : Set Triple) : Prop where
  halfspaces : ∃ S : Finset R4,halfspaceBody S=K
  compact : IsCompact K
  inBall : K⊆ball
  interior : (interior K).Nonempty
  regular : ∀ l,FacetPlane K l → ∃ f,even f ∧ ChordFace f q (sectionOn K l)

theorem measured_presentation {q : ℝ} (hq : 1<q) {K : Set Triple} (cell : PhysicalCell q K) :
    ∃ C : MeasuredCell,nativeBody C.native=K ∧ C.native.edgeCosh=q := by
  classical
  obtain ⟨S,e⟩ := cell.halfspaces
  obtain ⟨o,inside⟩ := cell.interior
  obtain ⟨T,_,same,fac⟩ := irredundant_planes S (e.symm ▸ inside)
  let rows : (↥T)→R4 := Subtype.val
  have eq : poly (fun j=>affineRow (rows j))=K := by
    rw [←e,←same]; ext z
    exact ⟨fun h l hl=>h ⟨l,hl⟩,fun h j=>h j.val j.property⟩
  have cut (j : ↥T) : facets rows j=sectionOn K j.val := by
    ext p; change (flat p∈poly _ ∧ _) ↔ (flat p∈K ∧ _); rw [eq]
  have regular (j : ↥T) : ∃ f,∃ Q : CyclicPolygon f,even f ∧ Q.body=facets rows j ∧
      pairing (Q.vertex 0) (Q.vertex 1)=q := by
    obtain ⟨f,k,d⟩ := cell.regular j.val (e ▸ (fac j.val j.property).1)
    obtain ⟨Q,body,len⟩ := polygon_from_chords k hq d
    exact ⟨f,Q,k,body.trans (cut j).symm,len⟩
  let C : CellData (↥T) := {
    rows := rows
    regular := fun i=>by obtain ⟨f,Q,k,face,_⟩ := regular i; exact ⟨f,Q,k,face⟩
    edgeCosh := q
    length := fun i a b h=>by
      obtain ⟨f,U,k,face,rfl,rfl⟩ := h
      obtain ⟨g,V,hg,vf,len⟩ := regular i
      exact (side_of_same_body U V k hg (face.trans vf.symm)).trans len
    compact := eq.symm ▸ cell.compact
    inBall := eq.symm ▸ cell.inBall
    interiorPoint := o
    strict := fun j=>(fac j.val j.property).2 }
  exact ⟨⟨↥T,C⟩,eq,rfl⟩

def physicalMeasure {q : ℝ} (hq : 1<q) {K : Set Triple} (C : PhysicalCell q K) : MeasuredCell :=
  (measured_presentation hq C).choose

theorem physical_measure_spec {q : ℝ} (hq : 1<q) {K : Set Triple} (C : PhysicalCell q K) :
    nativeBody (physicalMeasure hq C).native=K ∧ (physicalMeasure hq C).native.edgeCosh=q :=
  (measured_presentation hq C).choose_spec

/-- Across all edge lengths the canonical subdivision of a physical input
fills the original body and every full block is a measured prototype. -/
theorem physical_subdivision {q : ℝ} (hq : 1<q) {K : Set Triple} (C : PhysicalCell q K) :
    let M := physicalMeasure hq C
    (⋃₀ (fullBlocks M.native M.anchor))=K ∧ ∀ B∈fullBlocks M.native M.anchor,
      ∃ k : SquareHex.RootCodes.Shape,∃ g : Motion,g.toEquiv '' (flat ⁻¹' B)=flat ⁻¹' prototypeBody k q := by
  let M := physicalMeasure hq C
  have e := physical_measure_spec hq C
  refine ⟨(full_dual_cover M.native M.isVertex).trans e.1,?_⟩
  intro B h; obtain ⟨k,g,hit⟩ := block_ambient_shape M.native M.isVertex h
  exact ⟨k,g,e.2 ▸ hit⟩

end
end SquareHex.NativeSites.Physical
#print axioms SquareHex.NativeSites.Physical.measured_presentation
#print axioms SquareHex.NativeSites.Physical.physical_subdivision
