import E01JoinedAcross

namespace SquareHex.MixedMoves.Marked.NativeWalls
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation Census.PieceGluing
open SquareHex.NativeSites FreeInventory.Variable.Polygon KleinFans Template Internal Canonical MaterialCloud
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
variable {S : Type*} [Fintype S] {b : Bool} {T : Table S} {s : S} {ok : Valid b T}
local notation "A" => registered b T s ok
local notation "D" => SquareHex.Lift.Record.placed A representation (chambers b T)

private theorem incident_predicate {L X : Type*} {doms : L→Set X} {adj : L→L→Prop}
    (sym : Symmetric adj) (inject : Function.Injective (develop doms adj)) (p : X)
    (P : L→Prop) (stays : ∀ u v,adj u v → P u → p∈doms u → p∈doms v → P v)
    {x y : L} (px : p∈doms x) (inside : P x) (py : p∈doms y) : P y := by
  let pred (a : Piece doms) := a.2.val=p ∧ P a.1
  have along {a c : Piece doms} (eq : a.2.val=c.2.val) (edge : adj a.1 c.1) (yes : pred a) : pred c := by
    have cp:=eq.symm.trans yes.1
    exact ⟨cp,stays _ _ edge yes.2 (yes.1 ▸ a.2.property) (cp ▸ c.2.property)⟩
  let obs : Space doms adj→Prop := Quot.lift pred (by
    rintro a c ⟨id,edge⟩
    exact propext ⟨along id edge,along id.symm (sym edge)⟩)
  have eq := inject (a₁:=includeAt doms adj x p px) (a₂:=includeAt doms adj y p py) rfl
  have value : obs (includeAt doms adj x p px) := ⟨rfl,inside⟩
  exact (eq ▸ value : obs (includeAt doms adj y p py)).2

omit [Fintype S] in
private theorem same_incident (inject : Function.Injective (develop D (A).adj)) (p : Point)
    (P : FlagLabel T s ok→Prop)
    (stays : ∀ a r,P a → p∈D a → p∈D ((A).cross a r) → P ((A).cross a r))
    {x y : FlagLabel T s ok} (px : p∈D x) (inside : P x) (py : p∈D y) : P y := by
  apply incident_predicate (adj:=(A).adj) _ inject p P _ px inside py
  · rintro a _ ⟨r,rfl⟩
    exact ⟨r,Subtype.ext ((A).twice a.val r)⟩
  · rintro a _ ⟨r,rfl⟩
    exact stays a r


private theorem exposed_zero (U : Set Triple) (f : Triple →ᵃ[ℝ] ℝ) (side : ∀ x∈U,0≤f x) :
    IsExtreme ℝ U (U∩{p | f p=0}) := by
  refine ⟨inter_subset_left,?_⟩
  intro a ha b hb p hp seg
  obtain ⟨t,ht,e⟩:=openSegment_eq_image_lineMap ℝ a b ▸ seg
  have z:=hp.2
  change f p=0 at z
  rw [←e,f.apply_lineMap,AffineMap.lineMap_apply_ring] at z
  refine ⟨ha,le_antisymm ?_ (side a ha)⟩
  by_contra! lt
  linarith only [z,mul_pos (sub_pos.mpr ht.2) lt,mul_nonneg ht.1.le (side b hb)]

/-- A segment through a common point cannot stop partway along an edge
or a facet. Its ends propagate along every seam incident to the point. -/
theorem intersections_extreme (packets : ∀ a r,Nonempty (Packet b T a r)) {m : S→Bool}
    (sym : erasedSymmetric (V:=T) m) (walls : supportedCuts (s:=s) (ok:=ok) m)
    (whole : ∀ x : FlagLabel T s ok,m x.val.1=false →
      region m x∩heldPlane x⊆(flat '' modeledBody x)∩heldPlane x)
    (x y : FlagLabel T s ok) :
    IsExtreme ℝ (region m x) (region m x∩region m y) := by
  refine ⟨inter_subset_left,?_⟩
  intro a ha b hb z hz seg
  refine ⟨ha,?_⟩
  obtain ⟨p,⟨c,xc,pc⟩,id⟩:=hz.1
  obtain rfl:=id
  obtain ⟨p',⟨d,yd,pd⟩,eq⟩:=hz.2
  have same : p'=p := flat_inj eq
  subst p'
  let ends (q : FlagLabel T s ok) := a∈region m q ∧ b∈region m q
  have ec : ends c := by unfold ends;rw [←same_region packets sym xc];exact ⟨ha,hb⟩
  have ed : ends d := by
    refine same_incident (physical_injective packets) p ends ?_ pc ec pd
    intro u r before inU inN
    by_cases allow : r≠3 ∨ m u.val.1=true
    · have path : cluster m u ((A).cross u r) := Relation.ReflTransGen.single ⟨r,rfl,allow⟩
      unfold ends at before ⊢;rw [←same_region packets sym path];exact before
    · push_neg at allow
      obtain ⟨rfl,off⟩:=allow
      have kept : m u.val.1=false := by simpa using off
      let n:=(A).cross u 3
      let f:=((atLabel u).form 3).toAffineMap.comp sectionMap
      have ext : IsExtreme ℝ (region m u) (region m u∩heldPlane u) := exposed_zero _ f (by
        rintro _ ⟨q,hq,rfl⟩;exact walls u kept q hq)
      have touch : flat p∈region m u∩heldPlane u := ⟨⟨p,⟨u,.refl,inU⟩,rfl⟩,
        (contact u 3).on_plane ((domain_label _ _).mp inU) ((domain_label _ _).mp inN)⟩
      have advance : region m u∩heldPlane u⊆region m n := by
        refine (whole u kept).trans ((Prototypes.face_across u).trans ?_)
        apply image_mono
        rw [←physical_atom packets n]
        exact (atom_subset_group packets m n n).mpr .refl
      exact ⟨advance (ext.left_mem_of_mem_openSegment before.1 before.2 touch seg),
        advance (ext.right_mem_of_mem_openSegment before.1 before.2 touch seg)⟩
  rw [same_region packets sym yd];exact ed.1

namespace E01
theorem physical_tilings (i : Fin 14) : PhysicalTiling (length true) (bodiesAt i) := by
  apply (physical_tiling_iff_intersections i).mpr
  intro x y _
  exact intersections_extreme (presentations i).packets (presentations i).symmetric (presentations i).supports
    (fun z off=>(original_sections i z off).le) x y

end E01
end
end SquareHex.MixedMoves.Marked.NativeWalls
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.intersections_extreme
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.physical_tilings
