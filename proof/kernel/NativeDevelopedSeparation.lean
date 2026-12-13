import NativeDevelopedCoverage

namespace SquareHex.MixedMoves.Marked.NativeWalls
open Set Topology Census Census.Projective Census.Geometry Census.Geometry.Orientation Census.PieceGluing
open SquareHex.NativeSites FreeInventory.Variable.Polygon KleinFans Template Internal
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
variable {S : Type*} [Finite S] {b : Bool} {T : Table S} {s : S} {ok : Valid b T}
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

omit [Finite S] in
private theorem same_incident (inject : Function.Injective (develop D (A).adj)) (p : Point)
    (P : FlagLabel T s ok→Prop)
    (stays : ∀ a r,P a → p∈D a → p∈D ((A).cross a r) → P ((A).cross a r))
    {x y : FlagLabel T s ok} (px : p∈D x) (inside : P x) (py : p∈D y) : P y := by
  apply incident_predicate (adj:=(A).adj) _ inject p P _ px inside py
  · rintro a _ ⟨r,rfl⟩
    exact ⟨r,Subtype.ext ((A).twice a.val r)⟩
  · rintro a _ ⟨r,rfl⟩
    exact stays a r

private theorem strict_unique (packets : ∀ a r,Nonempty (Packet b T a r)) {p : Point}
    (x : FlagLabel T s ok) (px : p∈D x) (strict : ∀ r,0<(atLabel x).form r (sectionMap (flat p)))
    (y : FlagLabel T s ok) (py : p∈D y) : y=x := by
  apply same_incident (physical_injective packets) p (fun a=>a=x) _ px rfl py
  rintro a r rfl hp next
  exact False.elim ((strict r).ne' ((contact a r).on_plane ((domain_label _ _).mp hp) ((domain_label _ _).mp next)))

theorem physical_interiors (packets : ∀ a r,Nonempty (Packet b T a r)) {m : S→Bool}
    (sym : erasedSymmetric (V:=T) m) (x y : FlagLabel T s ok) (ne : region m x≠region m y) :
    Disjoint (interior (region m x)) (interior (region m y)) := by
  apply Set.disjoint_left.mpr
  intro v hx hy
  obtain ⟨p,⟨a,path,pa⟩,rfl⟩:=interior_subset hx
  have c := (atLabel a).section_hull
  have conv : Convex ℝ (cut (atLabel a).ray) := by rw [c];exact convex_convexHull .. 
  have cl : flat p∈closure (interior (cut (atLabel a).ray)) := by
    rw [conv.closure_interior_eq_closure_of_nonempty_interior (atLabel a).full]
    exact subset_closure ((domain_label _ _).mp pa)
  obtain ⟨z,zy,za⟩:=mem_closure_iff.mp cl _ isOpen_interior hy
  obtain ⟨q,⟨d,dp,qd⟩,rfl⟩:=interior_subset zy
  have qa : q∈D a := (domain_label _ _).mpr (interior_subset za)
  have strict (r : I4) : 0<(atLabel a).form r (sectionMap (flat q)) := by
    let f:=((atLabel a).form r).toAffineMap.comp sectionMap
    apply Canonical.ConvexRegions.strict_inside_support (w:=Tetra.normalize ((atLabel ((A).cross a r)).ray r)) f za (fun v h=>((atLabel a).halfspaces _).mp h r)
    change (atLabel a).form r (sectionMap (Tetra.normalize ((atLabel ((A).cross a r)).ray r)))<0
    rw [Tetra.at_normalize ((atLabel ((A).cross a r)).time r).ne',map_smul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr ((atLabel ((A).cross a r)).time r)) (contact a r).other
  have id:=strict_unique packets a qa strict d qd
  exact ne ((same_region packets sym path).trans (same_region packets sym (id ▸ dp)).symm)

theorem finite_hull (packets : ∀ a r,Nonempty (Packet b T a r)) {m : S→Bool}
    (sym : erasedSymmetric (V:=T) m) (walls : supportedCuts (s:=s) (ok:=ok) m)
    (x : FlagLabel T s ok) (finite : {y | cluster m x y}.Finite) :
    ∃ F : Set Triple,F.Finite ∧ convexHull ℝ F=region m x := by
  let C := {y : FlagLabel T s ok // cluster m x y}
  letI : Finite C := finite
  let F := range (fun y : C × I4=>Tetra.normalize ((atLabel y.1.val).ray y.2))
  refine ⟨F,finite_range _,Subset.antisymm (convexHull_min ?_ (convex_group packets sym walls x)) ?_⟩
  · rintro _ ⟨⟨y,j⟩,rfl⟩
    exact contains_cut m y.property ((atLabel y.val).vertex_mem j)
  · rintro _ ⟨p,⟨y,path,hp⟩,rfl⟩
    have mem:=(domain_label _ _).mp hp
    rw [(atLabel y).section_hull] at mem
    apply convexHull_mono (𝕜:=ℝ) (s:=range (fun j=>Tetra.normalize ((atLabel y).ray j))) (t:=F) _ mem
    rintro _ ⟨j,rfl⟩;exact ⟨(⟨y,path⟩,j),rfl⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.physical_interiors
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.finite_hull
