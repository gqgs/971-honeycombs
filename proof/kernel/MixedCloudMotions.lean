import MixedFacetOwnership

/-! Unrooted physical ranked flags determine the registered adjacency.
After this reconstruction the unmarked unions determine every saturated
facet bit. No equivariance of a candidate bijection of labels is assumed. -/
namespace SquareHex.MixedMoves.Marked
open Set Census Census.Geometry Census.Geometry.Orientation KleinFans Template
open FreeInventory.Variable.Polygon SquareHex.NativeSites
noncomputable section

variable {S U : Type*} {b : Bool} {V : Table S} {Y : Table U} {s : S} {u : U}
    {ok : Valid b V} {oy : Valid b Y}
abbrev FlagLabel (V : Table S) (s : S) (ok : Valid b V) := (registered b V s ok).Label
def flagCloud (V : Table S) (s : S) (ok : Valid b V) : Set (I4×(I4→Point)) :=
  range (fun x : FlagLabel V s ok=>(V.tag x.val.1,fun j=>corner j x))
def moveFlag (g : Motion) (x : I4×(I4→Point)) : I4×(I4→Point) :=
  (x.1,fun j=>g.toEquiv (x.2 j))

private theorem cloud_pairs (g : Motion)
    (h : moveFlag g '' flagCloud V s ok=flagCloud Y u oy) :
    (∀ x : FlagLabel V s ok,∃ y : FlagLabel Y u oy,
      V.tag x.val.1=Y.tag y.val.1 ∧ cornerMatch g x y) ∧
    (∀ y : FlagLabel Y u oy,∃ x : FlagLabel V s ok,
      V.tag x.val.1=Y.tag y.val.1 ∧ cornerMatch g x y) := by
  constructor
  · intro x
    have mem := mem_image_of_mem (moveFlag g) (show (_,fun j=>corner j x)∈flagCloud V s ok from mem_range_self x)
    rw [h] at mem
    obtain ⟨y,eq⟩ := mem
    exact ⟨y,(congrArg Prod.fst eq).symm,fun j=>(congrFun (congrArg Prod.snd eq) j).symm⟩
  · intro y
    have mem : (_,fun j=>corner j y)∈flagCloud Y u oy := mem_range_self y
    rw [←h] at mem
    obtain ⟨_,⟨x,rfl⟩,eq⟩ := mem
    exact ⟨x,congrArg Prod.fst eq,fun j=>congrFun (congrArg Prod.snd eq) j⟩

structure FlagMotion (g : Motion) (V : Table S) (Y : Table U) (s : S) (u : U)
    (ok : Valid b V) (oy : Valid b Y) where
  labels : FlagLabel V s ok ≃ FlagLabel Y u oy
  tags : ∀ x,V.tag x.val.1=Y.tag (labels x).val.1
  corners : ∀ x,cornerMatch g x (labels x)
  crosses : ∀ x r,labels ((registered b V s ok).cross x r)=(registered b Y u oy).cross (labels x) r

/-- Unique matching of individual chambers from their unordered cloud.
The adjacent labels of the isometry are deduced using physical panel incidence. -/
def recoverCloud [Finite S] [Finite U] (g : Motion)
    (pv : ∀ a r,Nonempty (Packet b V a r)) (py : ∀ a r,Nonempty (Packet b Y a r))
    (h : moveFlag g '' flagCloud V s ok=flagCloud Y u oy) : FlagMotion g V Y s u ok oy := by
  let h1 := (cloud_pairs g h).1
  let f := fun x=>(h1 x).choose
  have c (x) : cornerMatch g x (f x) := (h1 x).choose_spec.2
  have inj : Function.Injective f := by
    intro x z eq
    apply corners_injective pv
    intro j
    exact g.toEquiv.injective ((c x j).trans (eq ▸ (c z j).symm))
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x,_,p⟩ := (cloud_pairs g h).2 y
    exact ⟨x,match_unique py g (c x) p⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,fun x=>(h1 x).choose_spec.1,c,
    fun x r=>forced_cross py g r (c x) (c _)⟩

private theorem chamber_hull (x : FlagLabel V s ok) (p : Point) :
    p∈(registered b V s ok).placed representation (chambers b V) x ↔
    flat p∈convexHull ℝ (flat '' range (fun j=>corner j x)) := by
  rw [domain_label,(atLabel x).section_hull,←range_comp]
  simp only [Function.comp_def,corner_flat]

theorem FlagMotion.dom {g : Motion} (F : FlagMotion g V Y s u ok oy) (x) (p : Point) :
    p∈(registered b V s ok).placed representation (chambers b V) x ↔
    g.toEquiv p∈(registered b Y u oy).placed representation (chambers b Y) (F.labels x) := by
  rw [chamber_hull,chamber_hull]
  have imgs : g.toEquiv '' range (fun j=>corner j x)=range (fun j=>corner j (F.labels x)) := by
    rw [←range_comp]; congr 1; funext j; exact F.corners x j
  rw [←imgs]; exact finite_hull_motion g (finite_range _) p

theorem path_iff {L K : Type*} (e : L≃K) (R : L→L→Prop) (Q : K→K→Prop)
    (edge : ∀ a b,R a b ↔ Q (e a) (e b)) (a b : L) :
    Relation.ReflTransGen R a b ↔ Relation.ReflTransGen Q (e a) (e b) := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ((edge _ _).mp h)
  · intro path
    have back {x y : K} (h : Relation.ReflTransGen Q x y) : Relation.ReflTransGen R (e.symm x) (e.symm y) := by
      induction h with
      | refl => exact .refl
      | tail _ z ih => apply ih.tail; apply (edge _ _).mpr; simpa using z
    simpa using back path

theorem image_union {L K X : Type*} (f : X≃X) (e : L≃K) (D : L→Set X) (E : K→Set X)
    (P : L→Prop) (Q : K→Prop) (p : ∀ a,P a ↔ Q (e a)) (d : ∀ a x,x∈D a ↔ f x∈E (e a)) :
    f '' {x | ∃ a,P a ∧ x∈D a}={x | ∃ a,Q a ∧ x∈E a} := by
  ext x; obtain ⟨y,rfl⟩ := f.surjective x
  rw [f.injective.mem_set_image]
  constructor
  · rintro ⟨a,ha,hy⟩; exact ⟨e a,(p a).mp ha,(d a y).mp hy⟩
  · rintro ⟨c,hc,hy⟩; obtain ⟨a,rfl⟩ := e.surjective c
    exact ⟨a,(p a).mpr hc,(d a y).mpr hy⟩

theorem FlagMotion.atoms {g : Motion} (F : FlagMotion g V Y s u ok oy) (x) :
    g.toEquiv '' atomicBody x=atomicBody (F.labels x) := by
  apply image_union g.toEquiv F.labels _ _ _ _ _ F.dom
  intro y
  apply path_iff
  intro a c
  constructor
  · rintro ⟨r,ne,rfl⟩; exact ⟨r,ne,(F.crosses a r).symm⟩
  · rintro ⟨r,ne,z⟩; exact ⟨r,ne,F.labels.injective ((F.crosses a r).trans z)⟩

def groupFamily (V : Table S) (s : S) (ok : Valid b V) (m : S→Bool) :=
  range (fun x : FlagLabel V s ok=>groupedBody m x)

theorem FlagMotion.common {g : Motion} (F : FlagMotion g V Y s u ok oy) (m : S→Bool) (n : U→Bool)
    (bodies : (fun D : Set Point=>g.toEquiv '' D) '' groupFamily V s ok m=groupFamily Y u oy n) (x y) :
    commonBody m x y ↔ commonBody n (F.labels x) (F.labels y) := by
  constructor
  · rintro ⟨z,a,c⟩
    have mem := mem_image_of_mem (fun D : Set Point=>g.toEquiv '' D)
      (show groupedBody m z∈groupFamily V s ok m from mem_range_self z)
    rw [bodies] at mem
    obtain ⟨w,eq⟩ := mem
    change groupedBody n w=g.toEquiv '' groupedBody m z at eq
    refine ⟨w,?_,?_⟩
    · rw [eq,←F.atoms]; exact image_mono a
    · rw [eq,←F.atoms]; exact image_mono c
  · rintro ⟨w,a,c⟩
    have mem : groupedBody n w∈groupFamily Y u oy n := mem_range_self w
    rw [←bodies] at mem
    obtain ⟨_,⟨z,rfl⟩,eq⟩ := mem
    refine ⟨z,?_,?_⟩
    · rw [←F.atoms,←eq] at a; exact (image_subset_image_iff g.toEquiv.injective).mp a
    · rw [←F.atoms,←eq] at c; exact (image_subset_image_iff g.toEquiv.injective).mp c

theorem recover_from_bodies [Fintype S] [Fintype U] (g : Motion)
    (pv : ∀ a r,Nonempty (Packet b V a r)) (py : ∀ a r,Nonempty (Packet b Y a r))
    (m : S→Bool) (n : U→Bool) (sm : erasedSymmetric (V:=V) m) (sn : erasedSymmetric (V:=Y) n)
    (cm : supportedCuts (b:=b) (s:=s) (ok:=ok) m) (cn : supportedCuts (b:=b) (s:=u) (ok:=oy) n)
    (cloud : moveFlag g '' flagCloud V s ok=flagCloud Y u oy)
    (bodies : (fun D : Set Point=>g.toEquiv '' D) '' groupFamily V s ok m=groupFamily Y u oy n)
    (root : cornerMatch g (registered b V s ok).rootLabel (registered b Y u oy).rootLabel) :
    rankAlignment g m n s u ok oy ∧ ∃ pairs,shortChecks V Y m n s u pairs := by
  let F := recoverCloud g pv py cloud
  have colors (x) : m x.val.1=n (F.labels x).val.1 := by
    have c := F.common m n bodies x ((registered b V s ok).cross x 3)
    rw [F.crosses] at c
    have h := (bit_iff_common pv m sm cm x).trans (c.trans (bit_iff_common py n sn cn (F.labels x)).symm)
    cases a : m x.val.1 <;> cases d : n (F.labels x).val.1 <;> simp_all
  have align := from_unordered m n g py (fun x=>⟨F.labels x,F.corners x,Prod.ext (F.tags x) (colors x)⟩) root
  exact ⟨align,finite_marks_of_alignment m n align⟩

end
end SquareHex.MixedMoves.Marked
#print axioms SquareHex.MixedMoves.Marked.recoverCloud
#print axioms SquareHex.MixedMoves.Marked.FlagMotion.atoms
#print axioms SquareHex.MixedMoves.Marked.FlagMotion.common
#print axioms SquareHex.MixedMoves.Marked.recover_from_bodies
