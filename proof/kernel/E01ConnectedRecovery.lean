import E01CenteredBareHull
import NativeNearestCofinal

namespace SquareHex.E01Mass.Centered
open Set SquareHex.KleinNearest Census.Geometry
noncomputable section
universe u

/-- Chart at one flag in a developed component. -/
structure MaterialChart where
  key : Key
  move : Motion

def MaterialChart.point (a : MaterialChart) (i : Id) := a.move.toEquiv (placement a.key i)
def MaterialChart.listed (a : MaterialChart) : Set Point := a.move.toEquiv '' cloud a.key
def MaterialChart.vertices (a : MaterialChart) : Set Point := a.move.toEquiv '' proto a.key

/-- The single-seam check transmits each listed point back into the neighbor's
list in the actual developed coordinates. Repetitions are allowed. -/
def MaterialChart.back (a b : MaterialChart) :=
  ∀ j∈material b.key,∃ i∈material a.key,a.point i=b.point j

private theorem listed_back {a b : MaterialChart} (h : a.back b) : b.listed⊆a.listed := by
  rintro _ ⟨_,⟨j,hj,rfl⟩,rfl⟩
  obtain ⟨i,hi,id⟩:=h j hj
  exact ⟨_,mem_image_of_mem _ hi,id⟩

private theorem convex_union_hull {I : Type*} (P : I→Set Point)
    (cv : Convex ℝ (flat '' (⋃ i,body (P i)))) :
    body (⋃ i,P i)=⋃ i,body (P i) := by
  have inc : flat '' (⋃ i,P i)⊆flat '' (⋃ i,body (P i)) := by
    apply image_mono
    rintro x hx;obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,subset_convexHull ℝ _ (mem_image_of_mem _ hi)⟩
  apply Subset.antisymm
  · intro p hp
    obtain ⟨q,hq,id⟩:=convexHull_min inc cv hp
    exact flat_inj id ▸ hq
  · intro p hp;obtain ⟨i,hi⟩:=mem_iUnion.mp hp
    exact convexHull_mono (image_mono (subset_iUnion P i)) hi

/-- A convex union of a connected system of placed E01 prototypes has
exactly those atom bodies as its intrinsic recovered family. Local seam
witnesses suffice. Neither a global corner list nor a global Delaunay
coverage certificate is an input. The component can be infinite. -/
theorem recovered_component {F : Type u} (charts : F→MaterialChart) (root : F) (edge : F→F→Prop)
    (paths : ∀ x y,Relation.ReflTransGen edge x y)
    (seams : ∀ {x y},edge x y → (charts x).back (charts y))
    (convex : Convex ℝ (flat '' (⋃ i,body (charts i).vertices))) :
    (corners (⋃ i,body (charts i).vertices)).Finite ∧
    corners (⋃ i,body (charts i).vertices) = (⋃ i,(charts i).vertices) ∧
    recovered (⋃ i,body (charts i).vertices)=range (fun i=>body (charts i).vertices) := by
  let S := ⋃ i,(charts i).vertices
  let native := ⋃ i,body (charts i).vertices
  let center (i : F):= (charts i).move.toEquiv origin
  have sub (x y : F) (path : Relation.ReflTransGen edge x y) : (charts y).listed⊆(charts x).listed := by
    induction path with
    | refl=>exact Subset.rfl
    | tail _ e ih=>exact (listed_back (seams e)).trans ih
  have cap (i : F) : S⊆(charts i).listed := by
    apply iUnion_subset;intro j
    exact (image_mono (model_sub (charts j).key)).trans (sub i j (paths i j))
  let pull (i : F) := (charts i).move.toEquiv.symm '' S
  have base (i : F) : proto (charts i).key⊆pull i := by
    intro v hv
    exact ⟨_,subset_iUnion _ i (mem_image_of_mem _ hv),Equiv.symm_apply_apply _ _⟩
  have outer (i : F) : pull i⊆cloud (charts i).key := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨v,hv,rfl⟩:=cap i hp
    simpa using hv
  have push (i : F) : (charts i).move.toEquiv '' pull i=S := Equiv.image_symm_image _ _
  have small (i : F) : (pull i).Finite :=
    ((Set.toFinite {j : Id | j∈material (charts i).key}).image (placement (charts i).key)).subset (outer i)
  have fin : S.Finite := push root ▸ (small root).image _
  have ne : S.Nonempty := by
    let i:=axisId (tag (charts root).key) 0
    exact ⟨(charts root).point i,subset_iUnion _ root (mem_image_of_mem _ (mem_image_of_mem _ (axes_listed _ 0)))⟩
  have nb : body S=native := convex_union_hull _ convex
  have cc : corners native=S := by
    rw [←nb,←push root,←body_image _ (small root),←corners_image,corners_subcloud (outer root)]
  have sites (i : F) : nearest S (center i)=(charts i).vertices := by
    change nearest S ((charts i).move.toEquiv origin)=_
    rw [←push i,←move_nearest,nearest_subcloud (base i) (outer i)]
    rfl
  have top (i : F) : (charts i).vertices∈maximalNearest S := by
    rw [←push i,←maximal_image]
    exact mem_image_of_mem _ (maximal_subcloud (base i) (outer i))
  have cover : convexHull ℝ (flat '' S) ⊆ ⋃ i,convexHull ℝ (flat '' nearest S (center i)) := by
    simp only [sites,←flat_body,nb]
    exact (image_iUnion ..).le
  refine ⟨cc.symm ▸ fin,cc,?_⟩
  change body '' maximalNearest (corners native)=_
  rw [cc]
  ext A;constructor
  · rintro ⟨_,⟨⟨c,rfl⟩,maximal⟩,rfl⟩
    obtain ⟨i,inc⟩:=nearest_cofinal fin ne center cover c
    exact ⟨i,congrArg body ((sites i).symm.trans ((maximal _ inc).antisymm inc))⟩
  · rintro ⟨i,rfl⟩
    exact mem_image_of_mem _ (top i)

/-- Physical presentations by connected E01 chart components. -/
structure Component where
  Flag : Type u
  charts : Flag→MaterialChart
  root : Flag
  edge : Flag→Flag→Prop
  paths : ∀ x y,Relation.ReflTransGen edge x y
  seams : ∀ {x y},edge x y → (charts x).back (charts y)
  convex : Convex ℝ (flat '' (⋃ i,body (charts i).vertices))

def Component.native (C : Component) := ⋃ i,body (C.charts i).vertices
def Component.atoms (C : Component) := range (fun i=>body (C.charts i).vertices)

private theorem family_recovery {J : Type*} (C : J→Component) :
    allRecovered (range (fun j=>(C j).native))=⋃ j,(C j).atoms := by
  ext A;constructor
  · rintro h;obtain ⟨_,⟨j,rfl⟩,ha⟩:=mem_iUnion₂.mp h
    have spec:=recovered_component (C j).charts (C j).root (C j).edge (C j).paths (C j).seams (C j).convex
    have w : recovered (C j).native=(C j).atoms:=spec.2.2
    exact mem_iUnion.mpr ⟨j,w ▸ ha⟩
  · rintro h;obtain ⟨j,hj⟩:=mem_iUnion.mp h
    have spec:=recovered_component (C j).charts (C j).root (C j).edge (C j).paths (C j).seams (C j).convex
    have w : recovered (C j).native=(C j).atoms:=spec.2.2
    exact mem_iUnion₂.mpr ⟨_,⟨j,rfl⟩,w.symm ▸ hj⟩

/-- The very same bare ambient transporter carries the atom families. The
inputs are connected local chart developments, per-seam point transmissions
and convexity. No equality of ambient stabilizers is postulated. -/
theorem ambient_transporter {I J : Type*} (C : I→Component) (D : J→Component) (g : Motion)
    (bare : (fun B : Set Point=>g.toEquiv '' B) '' range (fun i=>(C i).native)=range (fun j=>(D j).native)) :
    (fun B : Set Point=>g.toEquiv '' B) '' (⋃ i,(C i).atoms) = ⋃ j,(D j).atoms := by
  rw [←family_recovery C,←family_recovery D,←bare]
  apply all_recovered_image
  rintro _ ⟨i,rfl⟩
  exact (recovered_component (C i).charts (C i).root (C i).edge (C i).paths (C i).seams (C i).convex).1

end
end SquareHex.E01Mass.Centered
#print axioms SquareHex.E01Mass.Centered.recovered_component
#print axioms SquareHex.E01Mass.Centered.ambient_transporter
