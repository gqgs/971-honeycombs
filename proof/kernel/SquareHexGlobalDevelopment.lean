import PieceGluing
import KleinDevelopment

/-! Local finite residues in the sum-and-quotient topology. The family of
all placed chambers in the target need not be locally finite or embedded. -/
namespace SquareHex.Development
open Set Topology Census.PieceGluing
variable {I X : Type*} [TopologicalSpace X] (D : I → Set X) (adj : I → I → Prop)

/-- Finite star data before identifying points in the chamber quotient.
Only immediate seam neighbors through the point must be included. -/
structure Star (i : I) (p : X) where
  labels : Finset I
  root : i ∈ labels
  incident : ∀ j ∈ labels, p ∈ D j
  complete : ∀ j ∈ labels, ∀ k, (adj j k ∨ adj k j) → p ∈ D k → k ∈ labels
  window : Set X
  openWindow : IsOpen window
  center : p ∈ window
  covers : ∀ y ∈ window, ∃ j ∈ labels, y ∈ D j
  galleries : ∀ y ∈ window, ∀ j ∈ labels, ∀ k ∈ labels, y ∈ D j → y ∈ D k → Gallery D adj y j k

def finiteNeighbors := ∀ i, {j | adj i j ∨ adj j i}.Finite

private def border (s : Finset I) := {j | j ∉ s ∧ ∃ i ∈ s, adj i j ∨ adj j i}

private theorem finite_border (h : finiteNeighbors adj) (s : Finset I) : (border adj s).Finite := by
  apply (s.finite_toSet.biUnion (fun i _ => h i)).subset
  rintro j ⟨_,i,hi,edge⟩
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,edge⟩⟩

private def around {i p} (S : Star D adj i p) : Set X :=
  S.window ∩ (⋃ j : border adj S.labels, D j.val)ᶜ

private theorem around_open (closed : ∀ i, IsClosed (D i)) (finite : finiteNeighbors adj)
    {i p} (S : Star D adj i p) : IsOpen (around D adj S) := by
  letI := (finite_border adj finite S.labels).fintype
  exact S.openWindow.inter (isClosed_iUnion_of_finite (fun j : border adj S.labels => closed j.val)).isOpen_compl

private theorem center_in {i p} (S : Star D adj i p) : p ∈ around D adj S := by
  refine ⟨S.center,?_⟩
  intro mem
  obtain ⟨j,hj⟩ := mem_iUnion.mp mem
  obtain ⟨out,k,hk,edge⟩ := j.property
  exact out (S.complete k hk j.val edge hj)

private theorem stays {i p} (S : Star D adj i p) {x j k} (hx : x ∈ around D adj S)
    (hj : j ∈ S.labels) (hk : x ∈ D k) (edge : adj j k ∨ adj k j) : k ∈ S.labels := by
  by_contra out
  exact hx.2 (mem_iUnion.mpr ⟨⟨k,out,j,hj,edge⟩,hk⟩)

/-- The open sheet is defined on the genuine quotient. Its inverse image
on a chamber is its part over the window if its label occurs, else empty. -/
private def sheet {i p} (S : Star D adj i p) : Set (Space D adj) :=
  Quot.lift (fun a : Piece D => a.2.val ∈ around D adj S ∧ a.1 ∈ S.labels) (by
    rintro ⟨j,x,hx⟩ ⟨k,y,hy⟩ ⟨eq,edge⟩
    change x=y at eq; subst y
    apply propext
    exact ⟨fun h => ⟨h.1,stays D adj S h.1 h.2 hy (Or.inl edge)⟩,
      fun h => ⟨h.1,stays D adj S h.1 h.2 hx (Or.inr edge)⟩⟩)

private theorem sheet_open (closed : ∀ i, IsClosed (D i)) (finite : finiteNeighbors adj)
    {i p} (S : Star D adj i p) : IsOpen (sheet D adj S) := by
  change IsOpen (Quot.mk (Seam D adj) ⁻¹' sheet D adj S)
  apply isOpen_sigma_iff.mpr
  intro j
  change IsOpen {x : D j | x.val ∈ around D adj S ∧ j ∈ S.labels}
  by_cases h : j ∈ S.labels
  · simpa [h] using (around_open D adj closed finite S).preimage
      (continuous_subtype_val : Continuous (Subtype.val : D j → X))
  · simp [h]

private theorem dev_cont : Continuous (develop D adj) :=
  continuous_quot_lift _ (continuous_sigma fun _ => continuous_subtype_val)

private noncomputable def chart {i p} (closed : ∀ j, IsClosed (D j)) (S : Star D adj i p) :
    sheet D adj S ≃ₜ around D adj S := by
  let U := around D adj S
  let F (z : sheet D adj S) : U := ⟨develop D adj z.val,by
    obtain ⟨z,hz⟩ := z
    induction z using Quot.inductionOn with | _ a => exact hz.1⟩
  have inj : Function.Injective F := by
    rintro ⟨z,hz⟩ ⟨t,ht⟩ eq
    apply Subtype.ext
    induction z using Quot.inductionOn with | _ z =>
      induction t using Quot.inductionOn with | _ t =>
        rcases z with ⟨j,y,hy⟩; rcases t with ⟨k,z,hk⟩
        have same := congrArg Subtype.val eq
        change y=z at same; subst z
        exact (S.galleries y hz.1.1 j hz.2 k ht.2 hy hk).identifies hy hk
  have onto : Function.Surjective F := by
    rintro ⟨y,hy⟩
    obtain ⟨j,hj,mem⟩ := S.covers y hy.1
    exact ⟨⟨includeAt D adj j y mem,hy,hj⟩,rfl⟩
  let e := Equiv.ofBijective F ⟨inj,onto⟩
  refine ⟨e,((dev_cont D adj).comp continuous_subtype_val).subtype_mk _,?_⟩
  let B (j : S.labels) : Set U := {x | x.val ∈ D j.val}
  have un : ⋃ j,B j=univ := eq_univ_of_forall (fun x => by
    obtain ⟨j,hj,h⟩ := S.covers x.val x.property.1
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩)
  apply (locallyFinite_of_finite B).continuous un (fun j => (closed j.val).preimage continuous_subtype_val)
  intro j
  rw [continuousOn_iff_continuous_restrict]
  let lift (x : B j) : sheet D adj S := ⟨includeAt D adj j.val x.val.val x.property,x.val.property,j.property⟩
  have eq : (B j).restrict e.symm = lift := by
    funext x; apply e.injective; exact e.apply_symm_apply x.val
  change Continuous ((B j).restrict e.symm)
  rw [eq]
  have c : Continuous (fun x : B j => (⟨x.val.val,x.property⟩ : D j.val)) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact (continuous_quot_mk.comp ((continuous_sigmaMk (σ := fun j => D j) (i := j.val)).comp c)).subtype_mk _

/-- Local finite residues imply a local homeomorphism of the entire
labelled quotient. Pieces with labels outside the residue may accumulate
in target coordinates. No global local-finiteness assumption is needed. -/
theorem local_development (closed : ∀ i, IsClosed (D i)) (finite : finiteNeighbors adj)
    (stars : ∀ i p, p ∈ D i → Nonempty (Star D adj i p)) : IsLocalHomeomorph (develop D adj) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro z
  induction z using Quot.inductionOn with | _ a =>
    obtain ⟨S⟩ := stars a.1 a.2.val a.2.property
    have here : Quot.mk _ a ∈ sheet D adj S := ⟨center_in D adj S,S.root⟩
    refine ⟨sheet D adj S,(sheet_open D adj closed finite S).mem_nhds here,?_⟩
    exact (around_open D adj closed finite S).isOpenEmbedding_subtypeVal.comp
      (chart D adj closed S).isOpenEmbedding

theorem quotient_hausdorff [T2Space X] (closed : ∀ i, IsClosed (D i)) (finite : finiteNeighbors adj)
    (stars : ∀ i p, p ∈ D i → Nonempty (Star D adj i p)) : T2Space (Space D adj) := by
  constructor
  intro z t diff
  induction z using Quot.inductionOn with | _ z =>
    induction t using Quot.inductionOn with | _ t =>
      rcases z with ⟨i,x,hx⟩; rcases t with ⟨j,y,hy⟩
      by_cases same : x=y
      · subst y
        obtain ⟨S⟩ := stars i x hx
        obtain ⟨T⟩ := stars j x hy
        refine ⟨sheet D adj S,sheet D adj T,sheet_open D adj closed finite S,sheet_open D adj closed finite T,
          ⟨center_in D adj S,S.root⟩,⟨center_in D adj T,T.root⟩,Set.disjoint_left.mpr ?_⟩
        intro z
        induction z using Quot.inductionOn with | _ a =>
          intro hs ht
          have ms := S.incident a.1 hs.2
          exact diff (((S.galleries x S.center i S.root a.1 hs.2 hx ms).identifies hx ms).trans
            ((T.galleries x T.center a.1 ht.2 j T.root ms hy).identifies ms hy))
      · obtain ⟨u,v,ou,ov,hu,hv,dis⟩ := t2_separation same
        exact ⟨_,_,ou.preimage (dev_cont D adj),ov.preimage (dev_cont D adj),hu,hv,dis.preimage _⟩

/-- A globally injective and surjective developing map with finite source
stars yields a locally finite *target* family of chambers. Over the open
window a label outside the star would represent the same quotient point as
one inside the star, contrary to the saturated sheet predicate. -/
theorem physical_locally_finite (finite : finiteNeighbors adj) (closed : ∀ i, IsClosed (D i))
    (stars : ∀ i p, p∈D i → Nonempty (Star D adj i p))
    (bij : Function.Bijective (develop D adj)) : LocallyFinite D := by
  intro x
  obtain ⟨z,eq⟩ := bij.surjective x
  induction z using Quot.inductionOn with
  | _ a =>
    rcases a with ⟨i,p,hp⟩
    change p=x at eq
    subst x
    obtain ⟨S⟩ := stars i p hp
    refine ⟨around D adj S,(around_open D adj closed finite S).mem_nhds (center_in D adj S),
      S.labels.finite_toSet.subset ?_⟩
    rintro j ⟨y,hj,hy⟩
    obtain ⟨k,hk,hy'⟩ := S.covers y hy.1
    have same := bij.injective (a₁:=includeAt D adj k y hy') (a₂:=includeAt D adj j y hj) rfl
    have mem : includeAt D adj k y hy' ∈ sheet D adj S := ⟨hy,hk⟩
    exact (same ▸ mem : includeAt D adj j y hj ∈ sheet D adj S).2

private def insertPiece (i : I) (x : D i) : Space D adj := includeAt D adj i x.val x.property

private theorem insert_cont (i : I) : Continuous (insertPiece D adj i) :=
  continuous_quot_mk.comp (continuous_sigmaMk (σ := fun j => D j) (i := i))

/-- Connected chamber domains and connected named seams imply a
preconnected quotient before any global injectivity is known. -/
theorem quotient_preconnected (pieces : ∀ i, IsPreconnected (D i))
    (joined : ∀ i j, Relation.ReflTransGen
      (fun a b => adj a b ∧ (D a ∩ D b).Nonempty) i j) : PreconnectedSpace (Space D adj) := by
  let L (i : I) := range (insertPiece D adj i)
  have full : ⋃ i, L i = univ := eq_univ_of_forall (fun z => by
    induction z using Quot.inductionOn with | _ a => exact mem_iUnion.mpr ⟨a.1,a.2,rfl⟩)
  have each (i : I) : IsPreconnected (L i) := by
    letI := isPreconnected_iff_preconnectedSpace.mp (pieces i)
    exact isPreconnected_range (insert_cont D adj i)
  constructor
  rw [←full]
  apply IsPreconnected.iUnion_of_reflTransGen each
  intro i j
  induction joined i j with
  | refl => exact .refl
  | tail _ next ih =>
    obtain ⟨edge,x,hx,hy⟩ := next
    apply ih.tail
    refine ⟨_,⟨⟨x,hx⟩,rfl⟩,⟨⟨x,hy⟩,?_⟩⟩
    exact (Quot.sound (r := Seam D adj) (a := ⟨_,⟨x,hx⟩⟩) (b := ⟨_,⟨x,hy⟩⟩) ⟨rfl,edge⟩).symm

section Motions
open Census.Geometry
variable (D : I → Set Point) (adj : I → I → Prop)

/-- Input for a deck transformation. Only the permutation of chamber
labels, placed domains and named seams is specified. -/
structure Relabel where
  labels : I ≃ I
  motion : Motion
  dom : ∀ i x, x ∈ D i ↔ motion.toEquiv x ∈ D (labels i)
  seam : ∀ i j, adj i j ↔ adj (labels i) (labels j)

private def inverse (r : Relabel D adj) : Relabel D adj where
  labels := r.labels.symm
  motion := r.motion.inv
  dom := fun i x => by simpa [Motion.inv] using (r.dom (r.labels.symm i) (r.motion.toEquiv.symm x)).symm
  seam := fun i j => by simpa using (r.seam (r.labels.symm i) (r.labels.symm j)).symm

private def act (r : Relabel D adj) : Space D adj → Space D adj :=
  Quot.lift (fun a : Piece D => includeAt D adj (r.labels a.1) (r.motion.toEquiv a.2.val)
    ((r.dom _ _).mp a.2.property)) (by
      rintro ⟨i,x,hx⟩ ⟨j,y,hy⟩ ⟨eq,edge⟩
      exact Quot.sound ⟨congrArg r.motion.toEquiv eq,(r.seam _ _).mp edge⟩)

private theorem act_cont (r : Relabel D adj) : Continuous (act D adj r) := by
  apply continuous_quot_lift
  apply continuous_sigma
  intro i
  exact (insert_cont D adj (r.labels i)).comp
    ((r.motion.continuous.comp continuous_subtype_val).subtype_mk (fun x => (r.dom _ _).mp x.property))

private theorem include_eq {i j} {x y : Point} {hx : x∈D i} {hy : y∈D j} (a : i=j) (b : x=y) :
    includeAt D adj i x hx=includeAt D adj j y hy := by cases a; cases b; rfl

private noncomputable def homeo (r : Relabel D adj) : Space D adj ≃ₜ Space D adj where
  toFun := act D adj r
  invFun := act D adj (inverse D adj r)
  left_inv := fun z => by
    induction z using Quot.inductionOn with
    | _ a => exact include_eq D adj (r.labels.symm_apply_apply a.1) (r.motion.toEquiv.symm_apply_apply a.2.val)
  right_inv := fun z => by
    induction z using Quot.inductionOn with
    | _ a => exact include_eq D adj (r.labels.apply_symm_apply a.1) (r.motion.toEquiv.apply_symm_apply a.2.val)
  continuous_toFun := act_cont D adj _
  continuous_invFun := act_cont D adj _

/-- Whole-space development of an actual labelled-chamber quotient.
The finite local windows can be checked in placed stars. The chamber
adjacencies form a connected graph, and relabelling motions carry a single
compact root chamber to each label. No global packing, covering, discreteness,
Hausdorffness, preconnectedness or equivariant quotient action is assumed. -/
noncomputable def global_development (base : I) (point : D base) (compact : IsCompact (D base))
    (closed : ∀ i, IsClosed (D i)) (pieces : ∀ i, IsPreconnected (D i))
    (finite : finiteNeighbors adj) (stars : ∀ i p, p∈D i → Nonempty (Star D adj i p))
    (joined : ∀ i j, Relation.ReflTransGen (fun a b => adj a b ∧ (D a ∩ D b).Nonempty) i j)
    (moves : ∀ i, ∃ r : Relabel D adj, r.labels base=i) : Space D adj ≃ₜ Point := by
  letI := quotient_hausdorff D adj closed finite stars
  letI := quotient_preconnected D adj pieces joined
  let K := range (insertPiece D adj base)
  have ck : IsCompact K := by
    letI := isCompact_iff_compactSpace.mp compact
    exact isCompact_range (insert_cont D adj base)
  apply globalKlein (develop D adj) (insertPiece D adj base point) (local_development D adj closed finite stars) K ck
  intro z
  induction z using Quot.inductionOn with
  | _ v =>
    rcases v with ⟨i,p,hp⟩
    obtain ⟨r,ri⟩ := moves i
    have take : r.motion.toEquiv.symm p ∈ D base := (r.dom base _).mpr (by simpa [ri] using hp)
    let x : D base := ⟨_,take⟩
    refine ⟨insertPiece D adj base x,⟨x,rfl⟩,homeo D adj r,r.motion,?_,?_⟩
    · exact include_eq D adj ri (r.motion.toEquiv.apply_symm_apply p)
    · intro q
      induction q using Quot.inductionOn with | _ a => rfl

@[simp] theorem global_coordinate (base : I) (point : D base) (compact : IsCompact (D base))
    (closed : ∀ i, IsClosed (D i)) (pieces : ∀ i, IsPreconnected (D i))
    (finite : finiteNeighbors adj) (stars : ∀ i p, p∈D i → Nonempty (Star D adj i p))
    (joined : ∀ i j, Relation.ReflTransGen (fun a b => adj a b ∧ (D a ∩ D b).Nonempty) i j)
    (moves : ∀ i, ∃ r : Relabel D adj, r.labels base=i) (z : Space D adj) :
    global_development D adj base point compact closed pieces finite stars joined moves z = develop D adj z := rfl


/-- A compact representative for each of finitely many flag orbits suffices.
Different quotient states may have different chamber shapes or stabilizers. -/
noncomputable def global_finite_orbits {S : Type*} [Finite S] (rep : S → I)
    (s₀ : S) (point : D (rep s₀)) (compact : ∀ s, IsCompact (D (rep s)))
    (closed : ∀ i, IsClosed (D i)) (pieces : ∀ i, IsPreconnected (D i))
    (finite : finiteNeighbors adj) (stars : ∀ i p, p∈D i → Nonempty (Star D adj i p))
    (joined : ∀ i j, Relation.ReflTransGen (fun a b => adj a b ∧ (D a ∩ D b).Nonempty) i j)
    (moves : ∀ i, ∃ s, ∃ r : Relabel D adj, r.labels (rep s)=i) : Space D adj ≃ₜ Point := by
  letI := quotient_hausdorff D adj closed finite stars
  letI := quotient_preconnected D adj pieces joined
  let K (s : S) := range (insertPiece D adj (rep s))
  have ck (s : S) : IsCompact (K s) := by
    letI := isCompact_iff_compactSpace.mp (compact s)
    exact isCompact_range (insert_cont D adj (rep s))
  apply globalKlein (develop D adj) (insertPiece D adj (rep s₀) point)
    (local_development D adj closed finite stars) (⋃ s, K s) (isCompact_iUnion ck)
  intro z
  induction z using Quot.inductionOn with
  | _ v =>
    rcases v with ⟨i,p,hp⟩
    obtain ⟨s,r,ri⟩ := moves i
    let x : D (rep s) := ⟨r.motion.toEquiv.symm p,(r.dom (rep s) _).mpr (by simpa [ri] using hp)⟩
    refine ⟨insertPiece D adj (rep s) x,mem_iUnion.mpr ⟨s,x,rfl⟩,homeo D adj r,r.motion,?_,?_⟩
    · exact include_eq D adj ri (r.motion.toEquiv.apply_symm_apply p)
    · intro q
      induction q using Quot.inductionOn with | _ a => rfl

end Motions

end SquareHex.Development
#print axioms SquareHex.Development.local_development
#print axioms SquareHex.Development.quotient_hausdorff
#print axioms SquareHex.Development.quotient_preconnected
#print axioms SquareHex.Development.global_development
#print axioms SquareHex.Development.global_coordinate
#print axioms SquareHex.Development.global_finite_orbits
#print axioms SquareHex.Development.physical_locally_finite
