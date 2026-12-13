import NativeDualEnvelope
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Data.Set.Finite.Powerset

/-! Full-dimensional physical dual cells fill the native body. The
finite family is intrinsic; no list of candidate atom shapes is an
input. The cell types are a separate metric recognition question. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section
variable {I : Type*} [Finite I] (C : CellData I)

def fullBlocks (a : Point) : Set (Set Triple) :=
  {B | (interior B).Nonempty ∧ ∃ p : Point, (∀ i, affineRow (C.rows i) (flat p)<0) ∧
    B=dualBlock (physicalSites C a) p}

theorem blocks_finite (a : Point) : (fullBlocks C a).Finite := by
  let A := physicalSites C a
  apply ((physical_finite C a).finite_subsets.image (fun S : Set Point => convexHull ℝ (flat '' S))).subset
  rintro B ⟨_,p,_,rfl⟩
  exact ⟨nearestSet A p,fun _ h => h.1,rfl⟩

theorem full_dual_cover {a : Point} (base : Vertex C a) : ⋃₀ fullBlocks C a=nativeBody C := by
  classical
  let B := fullBlocks C a
  let K := nativeBody C
  let A := physicalSites C a
  have fin := physical_finite C a
  have closed (p : Point) : IsClosed (dualBlock A p) :=
    ((fin.subset (show nearestSet A p ⊆ A from fun _ h => h.1)).image flat).isCompact_convexHull.isClosed
  have coverClosed : IsClosed (⋃₀ B) := by
    rw [sUnion_eq_biUnion]
    exact (blocks_finite C a).isClosed_biUnion (by rintro _ ⟨_,p,_,rfl⟩; exact closed p)
  let V : Set Triple := {x | ∀ i, affineRow (C.rows i) x<0}
  have op : IsOpen V := by
    have eq : V=⋂ i,{x | affineRow (C.rows i) x<0} := by ext; simp [V]
    exact eq ▸ isOpen_iInter_of_finite (fun i => isOpen_lt (affineRow (C.rows i)).continuous_of_finiteDimensional continuous_const)
  have dense : closure V=K := by
    let g := fun i => -affineRow (C.rows i)
    have eq : V=SquareHex.Zone.positive univ g := by ext x; simp [V,SquareHex.Zone.positive,g]
    rw [eq,SquareHex.Zone.chamber_closure isClosed_univ convex_univ g (by
      refine ⟨C.interiorPoint,mem_univ _,?_⟩
      intro i; exact neg_pos.mpr (C.strict i))]
    ext x; simp [SquareHex.Zone.weak,K,nativeBody,poly,g]
  apply Set.Subset.antisymm
  · rintro x ⟨_,⟨_,p,_,rfl⟩,h⟩; exact native_dual_inside C base p h
  · change K⊆⋃₀ B
    rw [←dense]
    apply closure_minimal _ coverClosed
    intro x hx
    by_contra missing
    let U := V ∩ (⋃₀ B)ᶜ
    have openU : IsOpen U := op.inter coverClosed.isOpen_compl
    let thin := {S : Set Point // S⊆A ∧ interior (convexHull ℝ (flat '' S))=∅}
    have limited : {S : Set Point | S⊆A ∧ interior (convexHull ℝ (flat '' S))=∅}.Finite :=
      fin.finite_subsets.subset (fun _ h => h.1)
    letI : Finite thin := limited.to_subtype
    let avoid := fun S : thin => (convexHull ℝ (flat '' S.val))ᶜ
    have allDense : Dense (⋂ S : thin, avoid S) := dense_iInter_of_isOpen
      (fun S => ((fin.subset S.property.1).image flat).isCompact_convexHull.isClosed.isOpen_compl)
      (fun S => interior_eq_empty_iff_dense_compl.mp S.property.2)
    obtain ⟨z,hz,off⟩ := allDense.inter_open_nonempty U openU ⟨x,hx,missing⟩
    have zk : z∈K := fun i => (hz.1 i).le
    let y := kleinEquiv.symm ⟨z,C.inBall zk⟩
    obtain ⟨p,pi,inside⟩ := interior_dual_cover C base (y:=y) hz.1
    let S := nearestSet A p
    have full : (interior (dualBlock A p)).Nonempty := by
      by_contra empty
      have h := mem_iInter.mp off (⟨S,fun _ h => h.1,Set.not_nonempty_iff_eq_empty.mp empty⟩ : thin)
      exact h inside
    exact hz.2 ⟨dualBlock A p,⟨full,p,pi,rfl⟩,inside⟩

/-- For distinct full-dimensional blocks the Klein separator is proper
and their interiors are disjoint. The zero face on each is their entire
intersection. -/
theorem full_dual_faces {a : Point} (base : Vertex C a) {B D : Set Triple} (hb : B∈fullBlocks C a)
    (hd : D∈fullBlocks C a) (ne : B≠D) :
    Disjoint (interior B) (interior D) ∧ ∃ l : Triple →ᵃ[ℝ] ℝ, (∃ x, l x≠0) ∧
      (∀ x∈B, 0≤l x) ∧ (∀ x∈D, l x≤0) ∧ B∩{x | l x=0}=B∩D ∧ D∩{x | l x=0}=B∩D := by
  obtain ⟨_,p,pr,rfl⟩ := hb
  obtain ⟨_,q,qr,rfl⟩ := hd
  have get (o : Point) (inside : flat o∈nativeBody C) : (nearestSet (physicalSites C a) o).Nonempty := by
    obtain ⟨s,hs,hc⟩ := chamber_cover C base inside
    obtain ⟨v,eq⟩ := native_future_unit C base hs
    exact ⟨v,(metric_incident C base inside hs eq).1 hc⟩
  obtain ⟨v,hv⟩ := get p (fun i => (pr i).le)
  obtain ⟨w,hw⟩ := get q (fun i => (qr i).le)
  obtain ⟨l,le,ge,_,bf,df⟩ := dual_common_face hv hw
  have proper : ∃ x, l x≠0 := by
    by_contra! zero
    simp [zero] at bf df
    exact ne (Set.Subset.antisymm bf df)
  refine ⟨Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp (fun both => ?_)),l,proper,le,ge,bf,df⟩
  obtain ⟨x,⟨xb,xd⟩,off⟩ := SquareHex.Patch.avoid_affine_walls (fun _ : Unit => l) (fun _ => proper)
    (isOpen_interior.inter isOpen_interior) both
  exact off () (le_antisymm (ge x (interior_subset xd)) (le x (interior_subset xb)))

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.blocks_finite
#print axioms SquareHex.NativeSites.full_dual_cover
#print axioms SquareHex.NativeSites.full_dual_faces
