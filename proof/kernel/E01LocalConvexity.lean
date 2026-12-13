import NativeDevelopedWallBank

namespace SquareHex.MixedMoves.Marked.NativeWalls.E01LocalFill
open Set Topology Census Census.Projective Census.Geometry Census.Geometry.Orientation Census.PieceGluing
open SquareHex.NativeSites FreeInventory.Variable.Polygon KleinFans Template Internal
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
private theorem strict_inside_support {A : Set Triple} {o w : Triple} (v : Triple →ᵃ[ℝ] ℝ)
    (inside : o∈interior A) (half : ∀ p∈A,0≤v p) (out : v w<0) : 0<v o := by
  apply lt_of_le_of_ne (half _ (interior_subset inside))
  intro zero
  have cl : o∈closure (openSegment ℝ o w) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ o w)
  obtain ⟨z,hz,seg⟩ := mem_closure_iff.mp cl _ isOpen_interior inside
  obtain ⟨t,ht,rfl⟩ := openSegment_eq_image_lineMap ℝ o w ▸ seg
  have nz := half _ (interior_subset hz)
  rw [v.apply_lineMap,AffineMap.lineMap_apply_ring,←zero,mul_zero,zero_add] at nz
  exact (mul_neg_of_pos_of_neg ht.1 out).not_ge nz

variable {S : Type*} [Finite S] {b : Bool} {T : Table S} {s : S} {ok : Valid b T}
local notation "A" => registered b T s ok
local notation "D" => SquareHex.Lift.Record.placed A representation (chambers b T)

omit [Finite S] in
private theorem physical_closed (x : FlagLabel T s ok) : IsClosed (D x) := by
  have eq : D x=flat ⁻¹' cut (atLabel x).ray := Set.ext (domain_label x)
  rw [eq];exact (atLabel x).compact_body.isClosed

private theorem closed_union (packets : ∀ a r,Nonempty (Packet b T a r))
    (P : FlagLabel T s ok→Prop) : IsClosed {z | ∃ y,P y ∧ z∈D y} := by
  have stars (x : FlagLabel T s ok) (p : Point) (hp : p∈D x) : Nonempty (SquareHex.Development.Star D (A).adj x p) := by
    obtain ⟨r,off⟩:=no_common (atLabel x) (flat p)
    obtain ⟨Q⟩:=packets x.val.1 r
    exact packet_star x Q p hp off
  have lf := SquareHex.Development.physical_locally_finite D (A).adj (A).finite_adj physical_closed stars
    (whole_space b T s ok packets).bijective
  have e : {z | ∃ y,P y ∧ z∈D y}=⋃ y : {y // P y},D y.val := by ext z;simp
  rw [e]
  exact (lf.comp_injective (Subtype.val_injective (p:=P))).isClosed_iUnion (fun y=>physical_closed y.val)

private theorem covered (packets : ∀ a r,Nonempty (Packet b T a r)) (p : Point) : ∃ x : FlagLabel T s ok,p∈D x := by
  obtain ⟨z,h⟩:=(whole_space b T s ok packets).surjective p
  induction z using Quot.inductionOn with
  | _ a=>exact ⟨a.1,h ▸ a.2.property⟩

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

omit [Finite S] in
private theorem reverse_path {m : S→Bool} (sym : erasedSymmetric (V:=T) m) :
    Symmetric (cluster (s:=s) (ok:=ok) m) := by
  apply Relation.ReflTransGen.symmetric
  rintro u _ ⟨r,rfl,allow⟩
  refine ⟨r,Subtype.ext ((A).twice _ _),?_⟩
  rcases allow with ne|on
  · exact Or.inl ne
  · by_cases is3 : r=3
    · subst r;exact Or.inr ((sym u.val.1).trans on)
    · exact Or.inl is3

theorem convex_group (packets : ∀ a r,Nonempty (Packet b T a r)) {m : S→Bool}
    (sym : erasedSymmetric (V:=T) m) (walls : supportedCuts (s:=s) (ok:=ok) m) (x : FlagLabel T s ok) :
    Convex ℝ (flat '' groupedBody m x) := by
  classical
  let U := groupedBody m x
  let O : Set Point := {p | ∃ y,¬cluster m x y ∧ p∈D y}
  let K := convexHull ℝ (flat '' U)
  have closedU : IsClosed U := closed_union packets (cluster m x)
  have closedO : IsClosed O := closed_union packets (fun y=>¬cluster m x y)
  have cover (p : Point) : p∈U ∨ p∈O := by
    obtain ⟨y,py⟩:=covered (s:=s) (ok:=ok) packets p
    by_cases h : cluster m x y
    · exact Or.inl ⟨y,h,py⟩
    · exact Or.inr ⟨y,h,py⟩
  have sub : flat '' U⊆K := subset_convexHull ℝ _
  have ballK : K⊆ball := convexHull_min (fun _ ⟨p,_,eq⟩=>eq ▸ (kleinEquiv p).property) ballConvex
  have exclusive {p : Point} (ip : flat p∈interior K) (inU : p∈U) : p∉O := by
    obtain ⟨a,xa,hp⟩:=inU
    rintro ⟨z,notin,pz⟩
    apply notin
    apply same_incident (physical_injective packets) p (cluster m x) _ hp xa pz
    intro y r inside hy hn
    by_cases keep : r=3 ∧ m y.val.1=false
    · obtain ⟨rfl,off⟩:=keep
      let f := ((atLabel y).form 3).toAffineMap.comp sectionMap
      have half : K⊆f ⁻¹' Ici 0 := by
        apply convexHull_min _ ((convex_Ici (0:ℝ)).affine_preimage f)
        rintro _ ⟨q,⟨t,path,ht⟩,rfl⟩
        exact walls y off q ⟨t,(reverse_path sym inside).trans path,ht⟩
      let n:=(A).cross y 3
      have neg : f (Tetra.normalize ((atLabel n).ray 3))<0 := by
        change (atLabel y).form 3 (sectionMap _)<0
        rw [Tetra.at_normalize ((atLabel n).time 3).ne',map_smul,smul_eq_mul]
        exact mul_neg_of_pos_of_neg (inv_pos.mpr ((atLabel n).time 3)) (contact y 3).other
      have pos:=strict_inside_support f ip (fun _ h=>half h) neg
      exact False.elim (pos.ne' ((contact y 3).on_plane ((domain_label _ _).mp hy) ((domain_label _ _).mp hn)))
    · apply inside.tail
      exact ⟨r,rfl,or_iff_not_imp_left.mpr (fun same=>Bool.eq_true_of_not_eq_false (fun off=>keep ⟨not_not.mp same,off⟩))⟩
  have op : IsOpenMap flat := ballOpen.isOpenMap_subtype_val.comp coordinateHomeomorph.isOpenMap
  let G := flat '' Oᶜ
  let H := flat '' Uᶜ
  have dis : Disjoint G H := Set.disjoint_left.mpr (by
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,eq⟩
    have same : q=p := flat_inj eq
    exact (cover p).elim (same ▸ hq) hp)
  have repr {w} (hw : w∈K) : ∃ p : Point,flat p=w :=
    ⟨kleinEquiv.symm ⟨w,ballK hw⟩,congrArg Subtype.val (kleinEquiv.apply_symm_apply _)⟩
  have partition : interior K⊆G∪H := by
    intro w hw
    obtain ⟨p,rfl⟩:=repr (interior_subset hw)
    by_cases yes : p∈U
    · exact Or.inl ⟨p,exclusive hw yes,rfl⟩
    · exact Or.inr ⟨p,yes,rfl⟩
  have ch : cut (atLabel x).ray⊆flat '' U := by
    intro w hw
    rw [←(atLabel x).flat_body] at hw
    obtain ⟨p,hp,rfl⟩:=hw
    exact ⟨p,⟨x,.refl,(domain_label _ _).mpr hp⟩,rfl⟩
  obtain ⟨o,om⟩:=(atLabel x).full
  have io:=interior_mono (ch.trans sub) om
  obtain ⟨p,pu,eq⟩:=ch (interior_subset om)
  have interiorG : interior K⊆G := (convex_convexHull ℝ _).interior.isPreconnected.subset_left_of_subset_union
    (op _ closedO.isOpen_compl) (op _ closedU.isOpen_compl) dis partition ⟨o,io,p,exclusive (eq.symm ▸ io) pu,eq⟩
  have noH : closure (interior K)⊆Hᶜ := closure_minimal
    (interiorG.trans (fun _ hg=>Set.disjoint_left.mp dis hg)) (op _ closedU.isOpen_compl).isClosed_compl
  rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior ⟨o,io⟩] at noH
  have eqK : flat '' U=K := sub.antisymm (by
    intro w hw;obtain ⟨q,rfl⟩:=repr hw
    by_contra miss
    exact noH (subset_closure hw) ⟨q,fun h=>miss ⟨q,h,rfl⟩,rfl⟩)
  change Convex ℝ (flat '' U)
  rw [eqK];exact convex_convexHull .. 
end
end SquareHex.MixedMoves.Marked.NativeWalls.E01LocalFill
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01LocalFill.convex_group
