import NativeGroupingRecovery
import NativeSubdivisionMotions

/-! An unmarked native body determines the entire set of its grouped
physical atoms. This applies to finite groupings satisfying the measured
contact and whole-exterior-facet hypotheses of Grouping. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation
open FreeInventory.Variable FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.RootCodes
noncomputable section

/-- One represented native cell, together with its physically supplied
finite atomic decomposition. -/
structure PresentedGroup where
  F : Type
  A : Type
  J : A→Type
  [finiteF : Finite F]
  [finiteA : Finite A]
  [finiteJ : ∀ a,Finite (J a)]
  native : CellData F
  atom : (a : A)→CellData (J a)
  grouping : Grouping native atom
  models : ∀ a,∃ k q,1<q ∧ MetricSolid k q (nativeBody (atom a))

attribute [instance] PresentedGroup.finiteF PresentedGroup.finiteA PresentedGroup.finiteJ

def PresentedGroup.body (P : PresentedGroup) : Set Point := flat ⁻¹' nativeBody P.native
def PresentedGroup.pieces (P : PresentedGroup) : Set (Set Point) := range (fun a=>flat ⁻¹' nativeBody (P.atom a))

theorem PresentedGroup.union_pieces (P : PresentedGroup) : ⋃₀ P.pieces=P.body := by
  ext p
  change (∃ z∈range _,p∈z) ↔ flat p∈nativeBody P.native
  rw [←P.grouping.cover]
  simp

/-- Equality of the unmarked physical unions under an ambient isometry
recovers exactly the image of the set of constituent atomic bodies. -/
theorem group_motion_iff (P Q : PresentedGroup) (g : Motion) :
    g.toEquiv '' P.body=Q.body ↔ (fun X : Set Point=>g.toEquiv '' X) '' P.pieces=Q.pieces := by
  constructor
  · intro eq
    have moves : BodyMotion P.native Q.native g := by
      intro x
      change x∈P.body ↔ g.toEquiv x∈Q.body
      rw [←eq,g.toEquiv.injective.mem_set_image]
    obtain ⟨_,i,_,_,_,_⟩ := vertex_exists P.native
    obtain ⟨f,U,k,body⟩ := P.native.regular i
    have edge : Edge P.native (U.vertex 0) (U.vertex 1) := ⟨i,f,U,k,body,rfl,rfl⟩
    have source := (edge_vertices edge).1
    have target := (edge_vertices (((body_recovers_edges P.native Q.native moves).2.2 _ _).mp edge)).1
    have h := intrinsic_subdivision_motion P.native Q.native moves source
    rw [recover_model_grouping P.native P.atom source P.grouping P.models,
      recover_model_grouping Q.native Q.atom target Q.grouping Q.models] at h
    simpa only [PresentedGroup.pieces,←range_comp,Function.comp_def] using h
  · intro h
    rw [←P.union_pieces,←Q.union_pieces,←h]
    ext x
    constructor
    · rintro ⟨p,⟨B,mem,inB⟩,rfl⟩
      exact ⟨_,⟨B,mem,rfl⟩,p,inB,rfl⟩
    · rintro ⟨_,⟨B,mem,rfl⟩,p,inB,rfl⟩
      exact ⟨p,⟨B,mem,inB⟩,rfl⟩

def bodies {I : Type*} (P : I→PresentedGroup) := range (fun i=>(P i).body)
def piecesByOwner {I : Type*} (P : I→PresentedGroup) := range (fun i=>(P i).pieces)
def sameOwner {I : Type*} (P : I→PresentedGroup) (X Y : Set Point) :=
  ∃ i,X∈(P i).pieces ∧ Y∈(P i).pieces

/-- Ambient equivalence of arbitrary collections of native bodies is exactly
ambient equivalence of their collections of grouped physical atoms. Cell
indices, basepoints, and markings need not be preserved or supplied. -/
theorem unmarked_family_iff {I J : Type*} (P : I→PresentedGroup) (Q : J→PresentedGroup) (g : Motion) :
    (fun X : Set Point=>g.toEquiv '' X) '' bodies P=bodies Q ↔
    (fun V : Set (Set Point)=>(fun X : Set Point=>g.toEquiv '' X) '' V) '' piecesByOwner P=piecesByOwner Q := by
  simp only [bodies,piecesByOwner,←range_comp,Function.comp_def]
  rw [Set.ext_iff,Set.ext_iff]
  constructor
  · intro h V
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,eq⟩ := (h _).mp ⟨i,rfl⟩
      exact ⟨j,((group_motion_iff (P i) (Q j) g).mp eq.symm).symm⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨i,eq⟩ := (h _).mpr ⟨j,rfl⟩
      exact ⟨i,(group_motion_iff (P i) (Q j) g).mp eq⟩
  · intro h V
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,eq⟩ := (h _).mp ⟨i,rfl⟩
      exact ⟨j,((group_motion_iff (P i) (Q j) g).mpr eq.symm).symm⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨i,eq⟩ := (h _).mpr ⟨j,rfl⟩
      exact ⟨i,(group_motion_iff (P i) (Q j) g).mpr eq⟩

/-- In particular the deletion colour of two incident physical atoms (they
have the same native owner) is intrinsic to unmarked body equivalence. -/
theorem unmarked_preserves_deletion {I J : Type*} (P : I→PresentedGroup) (Q : J→PresentedGroup) (g : Motion)
    (h : (fun X : Set Point=>g.toEquiv '' X) '' bodies P=bodies Q) (X Y : Set Point) :
    sameOwner P X Y ↔ sameOwner Q (g.toEquiv '' X) (g.toEquiv '' Y) := by
  have map := (unmarked_family_iff P Q g).mp h
  constructor
  · rintro ⟨i,a,b⟩
    have mem := mem_image_of_mem (fun V : Set (Set Point)=>(fun Z : Set Point=>g.toEquiv '' Z) '' V) (show (P i).pieces∈piecesByOwner P from mem_range_self i)
    rw [map] at mem
    obtain ⟨j,eq⟩ := mem
    change (Q j).pieces=(fun Z : Set Point=>g.toEquiv '' Z) '' (P i).pieces at eq
    exact ⟨j,by rw [eq]; exact mem_image_of_mem _ a,by rw [eq]; exact mem_image_of_mem _ b⟩
  · rintro ⟨j,a,b⟩
    obtain ⟨_,⟨i,rfl⟩,eq⟩ := map.symm ▸ (show (Q j).pieces∈piecesByOwner Q from mem_range_self j)
    have inj : Function.Injective (fun Z : Set Point=>g.toEquiv '' Z) := g.toEquiv.injective.image_injective
    change (fun Z : Set Point=>g.toEquiv '' Z) '' (P i).pieces=(Q j).pieces at eq
    rw [←eq] at a b
    exact ⟨i,inj.mem_set_image.mp a,inj.mem_set_image.mp b⟩

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.group_motion_iff
#print axioms SquareHex.NativeSites.unmarked_family_iff
#print axioms SquareHex.NativeSites.unmarked_preserves_deletion
